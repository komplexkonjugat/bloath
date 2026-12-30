import Oath.Source.Aggregate.Resolve
import Oath.Source.Aggregate.Validate

/- v33 contains logical field indices, representation and alignment,
   not a second table of byte offsets. Bind those indices to one
   independently laid-out source declaration. Refuse ambiguous nominal
   matches, alternate representations and field alignment overrides. -/
namespace Oath.Source.Aggregate
open BIR.Generic.V31 (Module Fields Row OwnershipClass Slot)
set_option backward.match.sparseCases false

private def fields (prior : List Nat) (positional : Bool) (fs : List Member) (actual : Fields) : Bool :=
  actual.ranges.all Option.isNone && fs.length == actual.items.length &&
  (fs.zip actual.items).zipIdx.all fun ((a,b),i) =>
    (if positional then bytes (toString i) else a.name) == b.name &&
    a.hidden == b.isPrivate && b.alignment == 0 && byIndex prior a.ty == some b.ty

private def represents (m : Module) (prior : List Nat) (f : Form)
    (k : BIR.Generic.V31.Kind) : Bool := Id.run do
  let child := fun i j => byIndex prior i == some j
  match f,k with
  | .unit,.unit | .boolean,.boolean | .text,.text => return true
  | .int w s,.number t => return w == t.bits && s == t.signed
  | .slice a,.slice b | .view a,.view b | .buffer a,.buffer b => return child a b
  | .array a n,.array b l => return n == l && child a b
  | .tuple ts,.tuple us => return ts.mapM (byIndex prior) == some us
  | .vec _ buf,.record id =>
    let [d] := m.structs.filter (·.id == id) | return false
    return d.plain m.types && !d.copy && (d.repr matches .normal) && d.alignment == 0 &&
      fields prior false [⟨bytes "items",buf,false⟩] d.fields
  | .record _ _ fs copy,.record id =>
    let [d] := m.structs.filter (·.id == id) | return false
    return d.plain m.types && (d.repr matches .normal) && d.alignment == 0 && d.copy == copy &&
      fields prior false fs d.fields
  | .enumeration _ _ arms copy,.enumeration id =>
    let [d] := m.enums.filter (·.id == id) | return false
    return d.plain && (d.repr matches .normal) && d.alignment == 0 && d.copy == copy &&
      d.variants.length == arms.length && (arms.zip d.variants).all fun (a,(name,fs)) =>
        a.name == name && fields prior a.positional a.fields fs
  | _,_ => return false

structure Layouts where
  indices : List Nat
  names : Names
  vectors : List Nat

def layouts (target : Target) (ts : Types) (m : Module) : Option Layouts := do
  guard (validTypes target ts)
  let mut prior := []
  let mut names := []
  let mut vectors := []
  for (c,i) in ts.zipIdx do
    let [(k,j)] := m.types.zipIdx.filter (fun (k,_) => represents m prior c.form k) | none
    guard (!prior.contains j)
    match k with
    | .record id | .enumeration id =>
      guard (!names.any fun p : Nat × Nat => p.2 == id)
      names := (i,id)::names
      if c.form matches .vec .. then vectors := j::vectors
    | _ => pure ()
    prior := prior ++ [j]
  return ⟨prior,names,vectors⟩

private def plain : OwnershipClass := ⟨0,none⟩
private def owned : OwnershipClass := ⟨1,none⟩
private def staticText : OwnershipClass := ⟨3,none⟩

-- A LoadPlace copy, a loan and a take can all move the same bits.
-- Recheck precisely the cases that disappear in the Action projection.
private def transfer (m : Module) (ls : Layouts) (f : BIR.Generic.V31.Function)
    (regs : List OwnershipClass) (r : Row) : Bool := Id.run do
  let ty := fun i => (byIndex f.regs i).bind (byIndex m.types)
  let reg := fun i => byIndex regs i
  let act := r.instruction.action
  match act,r.ownership with
  | .strConst d _,none => return reg d == some staticText
  | .empty d _,none | .resize (.filled d ..),none => return reg d == some owned
  | .strLen _ a,none | .guard (.strByte _ a _) _,none => return (reg a).any (·.kind == 2)
  | .bufField d j ..,some (.read dst (.root p) loan) =>
    return d == dst && j == p.slot && reg d == some ⟨2,some loan⟩
  | .drop j,some (.drop (.root p) none none) =>
    return p.path.isEmpty && p.slot == j && (byIndex f.slots j).any fun s =>
      s.ownership == plain && s.localId.isSome && s.kind == 0
  | .copy (.reg d) (.reg src) true,none =>
    return reg d == some owned && reg src == some owned
  | .copy (.reg d) (.slot j) false,some (.read a (.root p) loan) =>
    return a == d && p.slot == j && p.path.isEmpty && ty d == some .text && reg d == some ⟨2,some loan⟩
  | .copy (.reg d) (.slot j) false,some (.copy a (.root p)) =>
    let some s := byIndex f.slots j | return false
    return a == d && p.slot == j && p.path.isEmpty && reg d == some plain && ty d != some .text &&
      (s.kind != 1 || s.ownership.kind == 1) &&
      (!(ty d matches some (.enumeration _)) || s.kind == 4 || s.ownership.kind == 1)
  | .copy (.reg d) (.slot j) true,some (.take a (.root p)) =>
    let some s := byIndex f.slots j | return false
    return a == d && p.slot == j && p.path.isEmpty && s.ownership == plain &&
      (s.kind == 1 || (s.kind == 0 && (ty d matches some (.enumeration _))))
  | .copy (.slot j) (.reg src) take,some (.fill (.root p) u) =>
    return p.slot == j && p.path.isEmpty && src == u.reg &&
      (if take then u.kind == 1 && reg src == some owned
       else u.kind == 2 && reg src == some staticText)
  | .copy (.slot j) (.reg src) false,none =>
    let some s := byIndex f.slots j | return false
    return reg src == some plain && !ls.vectors.contains s.ty && ty src != some .text
  | .extract d (.slot _) _ ,some (.copy a ..)
  | .variantRead d _ (.slot _) ..,some (.copy a ..)
  | .guard (.load d ..) _,some (.copy a ..) => return a == d && reg d == some plain
  | .copy ..,_ | .drop ..,_ | .bufField ..,_ => return false
  | _,o => return o.isNone

private def registerClasses (m : Module) (ls : Layouts) (f : BIR.Generic.V31.Function)
    (rows : List Row) : Option (List OwnershipClass) := do
  let reads := rows.filterMap fun r => match r.ownership with
    | some (.read d _ l) => some (d,l)
    | _ => none
  guard ((reads.map Prod.fst).Nodup ∧ (reads.map Prod.snd).Nodup)
  f.regs.zipIdx.mapM fun (t,d) => do
    let k ← byIndex m.types t
    if let some loan := reads.lookup d then
      guard (k matches .text | .buffer _)
      return ⟨2,some loan⟩
    if k == .text then return staticText
    if ls.vectors.contains t || (k matches .buffer _) then return owned
    return plain

private def paramKind (ts : Types) (i : Idx) : Option Nat := do
  match (← byIndex ts i).form with
  | .unit | .int .. | .boolean => return 2
  | .slice .. | .array .. | .view .. | .tuple .. | .record .. | .enumeration .. | .text => return 4
  | _ => none

-- Match each enum fork to its own scrutinee. A view parameter lends
-- the match temporary and its payloads; a local value is taken instead.
private def enumLoans (ts : Types) (steps : List Step) : List (Idx × Bool) × List Nat := Id.run do
  let mut temps := []
  let mut payloads := []
  let mut stack : List Bool := []
  let mut prev : Option Step := none
  let mut before : Option Step := none
  for step in steps do
    match step with
    | .fork =>
      let mut loan := false
      if let some (.typed t) := prev then
        if (byIndex ts t).any fun c => c.form matches .enumeration .. then
          if let some (.load x) := before then loan := x.viewParam
          temps := (t,loan)::temps
      stack := loan::stack
    | .join => stack := stack.tail
    | .bind x =>
      if !x.writable && stack.headD false then payloads := x.slot::payloads
    | _ => pure ()
    before := prev
    prev := some step
  return (temps.reverse,payloads)

private def slots (m : Module) (ts : Types) (ls : Layouts) (b : Body)
    (f : BIR.Generic.V31.Function) : Option (List (Nat × Nat)) := do
  let locals := b.steps.filterMap fun
    | .bind x => some x
    | _ => none
  let (matches',payloads) := enumLoans ts b.steps
  let mut temps := matches'
  let mut mapping := []
  let mut next := 0
  for (s,j) in f.slots.zipIdx do
    guard (s.id == j && !s.guarded)
    let k ← byIndex m.types s.ty
    let mut loan := false
    if let some l := s.localId then
      let x ← byIndex locals l
      guard (x.slot == l && byIndex ls.indices x.ty == some s.ty)
      mapping := (l,j)::mapping
      if let some p := byIndex b.sig.inputs l then
        let a ← byIndex f.params l
        guard (p.mode == .view && a.convention == 0 && a.slot == l && j == l &&
          a.ty == s.ty && paramKind ts p.ty == some s.kind)
      else
        loan := payloads.contains l
        guard (s.kind == (if loan then 1 else 0))
    else
      if k matches .enumeration _ then
        let (t,borrowed)::rest := temps | none
        guard (byIndex ls.indices t == some s.ty)
        temps := rest
        loan := borrowed
      guard (s.kind == (if !loan && (k matches .enumeration _) then 0 else 1))
    if loan then
      guard (s.ownership == ⟨1,some next⟩)
      -- Every borrowed scrutinee also consumes a discriminant loan.
      next := next + (if s.localId.isNone then 2 else 1)
    else guard (s.ownership == plain)
    guard (byIndex f.counted.slots j == some (loan,false))
  guard (temps.isEmpty && mapping.reverse.map Prod.fst == List.range locals.length)
  return mapping

structure FrameInfo where
  fn : Nat
  locals : List (Nat × Nat)

def frameInfo (m : Module) (p : Source.Program) (ls : Layouts) (b : Body) : Option FrameInfo := do
  let [(id,_)] := m.names.filter (·.2 == Scalar.linkedName b.sig.symbol) | none
  let [row] := m.frames.filter (·.fn.id == id) | none
  let f := row.fn
  guard (f.tail.clean && f.attrs.budget.isNone && f.attrs.overflow.isNone && f.returns &&
    byIndex ls.indices b.sig.result == some f.result && f.params.length == b.sig.inputs.length)
  let some eff := row.effects | none
  guard (eff.slots == f.slots.map Slot.ownership && eff.flags.isEmpty && eff.pairs == 0 &&
    eff.tokens == 0 && eff.blocks.all fun block =>
      block.edges.all List.isEmpty && block.insts.all fun (pre,post) => pre.isEmpty && post.isEmpty)
  let locals ← slots m p.types ls b f
  let rows := f.blocks.flatMap (·.rows)
  let regs ← registerClasses m ls f rows
  guard (eff.regs == regs && f.counted.regs == regs.map (fun r => (decide (r.kind ≥ 2),false)) &&
    rows.all (transfer m ls f regs))
  return ⟨id,locals⟩

structure Tables where
  layouts : Layouts
  frames : List (Symbol × FrameInfo)
  callees : List (Symbol × Callee)

def Tables.context (t : Tables) (m : Module) : Context :=
  ⟨m.image.code,fun fn l => (t.frames.find? (fun (_,f) => f.fn == fn)).bind fun (_,f) =>
    f.locals.lookup l⟩

private def paramType (ts : Types) (idx : Idx) : Option BIR.Generic.Input := do
  let word := fun t => (Scalar.scalarType ts t).map Scalar.TypeOf.width
  match (← byIndex ts idx).form with
  | .slice i => return .slice (← word i) none
  | .array i n => return .slice (← word i) (some n)
  | .text => return .leaf .text
  | _ => return .leaf (.word (← word idx))

def tables (s : Selection) (p : Source.Program) (m : Module) : Option Tables := do
  let platform := if s.target = .linux64 then "x86_64-unknown-linux-gnu" else "wasm32-unknown-unknown"
  guard (m.abi = .library ∧ m.target = bytes platform ∧ !m.usesArena)
  let ls ← layouts s.target p.types m
  let frames ← p.bodies.mapM fun b => do return (b.sig.symbol,← frameInfo m p ls b)
  guard ((frames.map Prod.fst).Nodup ∧ (frames.map (·.2.fn)).Nodup)
  guard ((frames.lookup s.entry).any (·.fn == m.entry))
  let calls := p.bodies.flatMap Body.calls
  let callees ← calls.mapM fun sig => do
    let info ← frames.lookup sig.symbol
    let args ← sig.inputs.mapM (paramType p.types ·.ty)
    let result ← Scalar.scalarType p.types sig.result
    return (sig.symbol,Callee.mk info.fn args result.width)
  return ⟨ls,frames,callees⟩

end Oath.Source.Aggregate
