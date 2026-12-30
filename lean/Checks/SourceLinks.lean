import Checks.Runner
import Checks.Translator
import Oath.BIR.Generic.Decode
import Oath.Source

/- Differential checks only. The source elaborator receives no linked
   types, indices, inferred layouts or names. A v33 link records ordered
   field types and representation constraints, not target byte offsets. -/
namespace Checks.Source.Links
open Oath.Source
open Oath.BIR.Generic.V31 (Module)
set_option backward.match.sparseCases false

private def fields (recurs : Idx → Nat → Bool) (positional : Bool)
    (fs : List Member) (actual : Oath.BIR.Generic.V31.Fields) : Bool :=
  actual.ranges.all Option.isNone && fs.length == actual.items.length &&
  (fs.zip actual.items).zipIdx.all fun ((a,b),i) =>
    (if positional then bytes (toString i) else a.name) == b.name &&
    a.hidden == b.isPrivate && b.alignment == 0 && recurs a.ty b.ty

-- Follow *both* tables from the actual parameter and result indices.
-- BIR may intern types in a completely different order from the reader.
private def agrees (ts : Types) (m : Module) : Nat → Idx → Nat → Bool
  | 0,_,_ => false
  | n+1,i,j => Id.run do
    let some c := ts[i]? | return false
    let some k := m.types[j]? | return false
    let sub := agrees ts m n
    let p := c.plan
    match c.form,k with
    | .unit,.unit => return p.size == 0
    | .boolean,.boolean => return p.size == 1
    | .int w s,.number t => return w == t.bits && s == t.signed && p.size*8 == t.bits
    | .float w,.float v => return w == v && p.size*8 == v
    | .lanes w a false,.floatLanes v b => return w == v && a == b && p.size*8 == v*b
    | .lanes _ n true,.array elem count =>
      return n == count && m.types[elem]? == some .boolean && p.size == count &&
        p.align == 1 && p.stride == some (count,1)
    | .array a len,.array b count =>
      return sub a b && len == count && ts[a]?.any fun elem =>
        p.stride == some (count,elem.plan.size) && p.size == count*elem.plan.size
    | .tuple as',.tuple bs =>
      return as'.length == bs.length && (as'.zip bs).all fun (a,b) => sub a b
    | .slice a,.slice b => return p.size == 16 && p.align == 8 && sub a b
    | .view a,.view b => return sub a b
    | .text,.text => return p.size == 24 && p.align == 8 && p.drop
    | .buffer a,.buffer b => return p.size == 24 && p.drop && sub a b
    | .vec _ buf,.record id =>
      let [d] := m.structs.filter (·.id == id) | return false
      return (d.repr matches .normal) && p.size == 24 && p.drop && d.alignment == 0 &&
        fields sub false [⟨bytes "items",buf,false⟩] d.fields
    | .record _ _ fs copy,.record id =>
      let [d] := m.structs.filter (·.id == id) | return false
      return d.plain m.types && (d.repr matches .normal) && d.alignment == 0 && d.copy == copy &&
        fields sub false fs d.fields
    | .enumeration _ _ arms copy,.enumeration id =>
      let [d] := m.enums.filter (·.id == id) | return false
      return d.plain && (d.repr matches .normal) && d.alignment == 0 && d.copy == copy &&
        d.variants.length == arms.length && (arms.zip d.variants).all fun (a,(name,fs)) =>
          a.name == name && fields sub a.positional a.fields fs
    | _,_ => return false

private def qualified (s : Symbol) : Bytes :=
  let pkg := if s.package.isEmpty then bytes "oath_input" else s.package
  pkg ++ [58] ++ List.intercalate [46] s.path

private def frame (p : Program) (m : Module) (b : Body) : Bool := Id.run do
  let [(id,_)] := m.names.filter (·.2 == qualified b.sig.symbol) | return false
  let [row] := m.frames.filter (·.fn.id == id) | return false
  let f := row.fn
  let check := agrees p.types m maxDepth
  if !check b.sig.result f.result || f.params.length != b.sig.inputs.length then return false
  for (x,y) in b.sig.inputs.zip f.params do
    if !check x.ty y.ty || x.mode.ctorIdx != y.convention then return false
    let some slot := f.slots[y.slot]? | return false
    match x.mode with
    | .move => if slot.kind != 3 then return false
    | .mut => if slot.kind != 5 then return false
    | .view => if slot.kind != 2 && slot.kind != 4 then return false
  -- The straight-line Vec and str examples each discharge one live
  -- owner. Compare its concrete DropSlot and referent with the source.
  let ds := b.steps.flatMap fun step => match step with
    | .cleanup scope slots => scope.filter (fun x => slots.contains x.slot)
    | _ => []
  let actual := f.blocks.flatMap fun block => block.rows.filterMap fun row =>
    match row.op with | .DropSlot i => some i | _ => none
  return ds.length == actual.length && (ds.zip actual).all fun (x,i) =>
    f.slots[i]?.any fun slot => slot.id == i && (slot.kind < 2 || slot.kind == 3) &&
      (slot.ownership.kind == 0 || slot.ownership.kind == 2) && check x.ty slot.ty

private def checkLink (name : String) (p : Program) (data : Bytes) : IO Unit := do
  let some m := Oath.BIR.Generic.V31.decodeModule data
    | throw (IO.userError s!"source: invalid v33 link {name}")
  let some root := p.bodies.head? | throw (IO.userError "empty closure")
  require s!"{name}: selected entry" (m.target == bytes "x86_64-unknown-linux-gnu" &&
    m.names.lookup m.entry == some (qualified root.sig.symbol))
  for b in p.bodies do
    if !b.sig.constant then
      require s!"{name}: linked signature and drops {b.sig.symbol.path}" (frame p m b)
  -- demo.mask returns a scalar. Follow the comparison's destination
  -- register through to select to inspect the intermediate mask type.
  if name == "mask" then
    let [i] := root.steps.filterMap (fun step => match step with
      | .typed i => if p.types[i]?.any (fun c => c.form matches .lanes _ _ true) then some i else none
      | _ => none) | throw (IO.userError "expected one source mask")
    let [entry] := m.frames.filter (·.fn.id == m.entry) | throw (IO.userError "mask frame")
    let rows := entry.fn.blocks.flatMap (·.rows)
    let [dst] := rows.filterMap (fun row => match row.op with
      | .LaneBinary d _ 23 _ _ => some d
      | _ => none) | throw (IO.userError "expected one SIMD less-than")
    let some j := entry.fn.regs[dst]? | throw (IO.userError "mask destination")
    let some (Oath.BIR.Generic.V31.Kind.array elem 2) := m.types[j]?
      | throw (IO.userError "expected a two-lane mask")
    require "comparison produces select's Boolean mask" (agrees p.types m maxDepth i j &&
      rows.any fun row => match row.op with
        | .LaneOp (some _) _ 4 [r,_,_] none .proved => r == dst
        | _ => false)
    require "wrong mask element" (!agrees p.types {m with types := m.types.set elem (.float 64)} maxDepth i j)
  -- Changing a signedness bit or a declaration offset is observable.
  if name == "amount" then
    let wrong := m.types.map fun k => match k with
      | .number t => Oath.BIR.Generic.V31.Kind.number {t with signed := !t.signed}
      | _ => k
    require "signedness mismatch" (!frame p {m with types := wrong} root)
    let records := m.structs.map fun d => {d with fields := {d.fields with
      items := d.fields.items.map fun f => {f with alignment := 16}}}
    require "field alignment mismatch" (!frame p {m with structs := records} root)

def complete (p : Program) : IO Unit := do
  let proc ← IO.Process.spawn {
    cmd := "gzip",args := #["-dc","Checks/wasm/complete.bir.gz"],stdout := .piped}
  let data ← proc.stdout.readBinToEnd
  require "complete source fixture" ((← proc.wait) == 0)
  checkLink "complete" p (data.data.toList.map UInt8.toNat)

-- These .hex files are the entire original.bir outputs of the
-- commands below, including frames outside the entry. Lean-only builds
-- always exercise them. In a built checkout also link the sources live.
def compareLinks (examples : List (String × String × String × Program)) : IO Unit :=
    IO.FS.withTempDir fun dir => do
  let cmd ← match ← IO.getEnv "OATH_BLOOD" with
    | some path => pure (some path)
    | none => do
      let bin : System.FilePath := "../build/bin/blood-oath"
      pure (if ← bin.pathExists then some bin.toString else none)
  for (name,file,entry,p) in examples do
    let frozen ← faultBytes s!"source/{name}"
    checkLink name p frozen
    if let some bin := cmd then
      let out := dir / name
      let result ← IO.Process.output {
        cmd := bin,args := #["goals",file,entry,"--safety","--json","--plan-out",out.toString]}
      require s!"live v33 {entry}: {result.stdout} {result.stderr}" (result.exitCode == 0)
      let data ← IO.FS.readBinFile (out / "original.bir")
      checkLink name p (data.data.toList.map UInt8.toNat)
  IO.println s!"Checked {examples.length} source/BIR v33 fixtures, live links: {cmd.isSome}"

end Checks.Source.Links
