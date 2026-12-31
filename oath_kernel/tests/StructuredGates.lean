import OathKernel

/- From lean/ after lake build OathKernel:
     lake env lean -s65536 --run ../oath_kernel/tests/StructuredGates.lean
   On trees predating the slots_of release example, pass its source
   directory as the sole argument to include those two source bodies in
   the differential. All five normalized jobs always run. No attachments
   are read. Only the temporary native driver has a filesystem capability. -/
open OathKernel OathKernel.Synth OathKernel.GraphCheck

private def driver := r#"
namespace oath_kernel

fn save(id: u64, p: CutPlan, price: (u64,u64,u64)) -> bool needs { std.sys.Fs } fails { std.sys.IoError } {
    let c = checked_cut(p,price) ?? return false
    let q = synth(p) ?? return false
    let data: Vec<u8> = []
    for x in [c.rows,c.ticks,c.pin_d,c.proof_d] { data.push_u64_le(x) }
    std.sys.Fs.write_atomic("$id.bill",data.view_of())?
    std.sys.Fs.write_atomic("$id.pin",q.job.consumer_pin.view_of())?
    std.sys.Fs.write_atomic("$id.detached",q.proof.view_of())?
    std.sys.Fs.write_atomic("$id.okc",c.certificate.view_of())?
    true
}

fn actual(k: Example, x: u64) -> Option<(u64,u64)> {
    match k {
        .Ilog => .Some((old_ilog(x),new_ilog(x)))
        .Varint => .Some((old_pb_varint_len(x),new_pb_varint_len(x)))
        .Value => .Some((old_value_size(x),new_value_size(x)))
        .Samples => .Some((old_frame_samples(x.to_u8()),new_frame_samples(x.to_u8())))
        .Slots => SLOT_BODY
    }
}

fn fixtures() -> u8 needs { std.sys.Fs } fails { std.sys.IoError } {
    let bits: Vec<u8> = []
    for w in [8u8,16,32,64] {
        let mask = width_mask(w) ?? return 15
        let checks: Vec<Option<u64>> = [unsigned_bit(.BitXor,w,mask,w,16),unsigned_bit(.BitNot,w,16,w,0)]
        for op in [BitOp.ShlWrap,BitOp.ShrWrap,BitOp.ShlChecked,BitOp.ShrChecked] {
            checks.push(unsigned_bit(op,w,mask,8,1))
            checks.push(unsigned_bit(op,w,1,8,w.to_u64()))
        }
        for x in checks { bits.append_move(as_index(x)) }
    }
    std.sys.Fs.write_atomic("lanes",bits.view_of())?
    let frame = framed_report(false) ?? return 13
    let changed = framed_report(true) ?? return 14
    std.sys.Fs.write_atomic("frame.pin",frame.pin.view_of())?
    std.sys.Fs.write_atomic("frame.ok",frame.proof.view_of())?
    std.sys.Fs.write_atomic("frame.bad",changed.proof.view_of())?
    let id = 0u64
    for k in slices() {
        for compact in [false,true] {
            let p = slice_plan(k,compact) ?? return 1
            if !save(id,p,k.price(compact))? { return 2 }
            id += 1
        }
    }
    for k in examples() {
        let p = normalized(k) ?? return 3
        if HAS_SLOTS || !(k is .Slots) {
            for i in 0..k.classes() {
                let x = k.input(i)
                let observed = actual(k,x) ?? return 4
                if k.evaluate(x) != .Some(observed) { return 5 }
            }
        }
        if !save(id,p,k.price())? { return 6 }
        id += 1
    }
    let cases = differences() ?? return 7
    for d in cases {
        let plan = d.counterexample() ?? return 8
        let q = synth(plan) ?? return 9
        if !d.refused() { return 10 }
        let desc = cert_descriptor(q.job.expected,[]) ?? return 11
        std.sys.Fs.write_atomic("$id.subject",desc.view_of())?
        std.sys.Fs.write_atomic("$id.pin",q.job.consumer_pin.view_of())?
        std.sys.Fs.write_atomic("$id.detached",q.proof.view_of())?
        std.sys.Fs.write_atomic("$id.left",d.left.view_of())?
        std.sys.Fs.write_atomic("$id.right",d.right.view_of())?
        id += 1
    }
    if id == 35 { 0 } else { 11 }
}

pub fn main() -> u8 needs { std.sys.Fs } { fixtures() ?? 12 }
"#

private def fixtures (dir : System.FilePath) (slots : Option System.FilePath) : IO Unit := do
  let base : System.FilePath := "../oath_kernel"
  for file in ["kernel/check","kernel/compute","kernel/data","kernel/graph","kernel/job",
               "kernel/rules","kernel/substitution","codec","cert","encode","boundary","synth",
               "operations","tests/boundary_tests","tests/structured_tests","tests/normalized_tests",
               "tests/distinguish_tests"] do
    let target := dir / ((file.replace "/" "_").replace "_tests" "" ++ ".blood")
    IO.FS.writeBinFile target (← IO.FS.readBinFile (base / (file ++ ".blood")))
  let ecosystem : System.FilePath := "../release-examples/ecosystem"
  let slotsPath := slots.getD (ecosystem / "slots_of")
  let hasSlots := slots.isSome || (← slotsPath.pathExists)
  for folder in ["ilog","varint_len","value_size","frame_samples","slots_of"] do
    if folder == "slots_of" && !hasSlots then continue
    let path := if folder == "slots_of" then slotsPath else ecosystem / folder
    let entry := if folder == "varint_len" then "pb_varint_len" else folder
    for (role,file) in [("old","reference"),("new",folder)] do
      let text ← IO.FS.readFile (path / (file ++ ".blood"))
      -- Keep the operation bodies unchanged. Avoid duplicate exported names.
      let body := text.replace "namespace example" "namespace oath_kernel"
        |>.replace "@oath\n" "" |>.replace s!"@export(\"{entry}\")\n" ""
        |>.replace s!"pub fn {entry}(" s!"pub fn {role}_{entry}("
      IO.FS.writeFile (dir / s!"{role}_{entry}.blood") body
  IO.FS.writeFile (dir / "package.blood")
    "Package { name: \"structured_cuts\", version: \"0.9.0\", toolchain: \"0.0.28\", caps: [.Fs] }\n"
  let slotBody := if hasSlots then ".Some((old_slots_of(x),new_slots_of(x)))" else ".None"
  IO.FS.writeFile (dir / "main.blood")
    ((driver.replace "SLOT_BODY" slotBody).replace "HAS_SLOTS" (toString hasSlots))
  let r ← IO.FS.withTempDir fun db => IO.Process.output {
    cmd := "blood", args := #["run","oath_kernel.main"], cwd := some dir,
    env := #[("BLOOD_DB",some db.toString)]}
  unless r.exitCode == 0 do
    throw (IO.userError s!"Blood differential ({r.exitCode}): {r.stdout}{r.stderr}")
  IO.println (if hasSlots then "Source comparisons: 475 classes across five source pairs"
    else "Source comparisons: 418 classes across four source pairs; slots_of normalized only")

private def loadBytes (dir : System.FilePath) (id : Nat) (suffix : String) : IO Bytes := do
  return (← IO.FS.readBinFile (dir / s!"{id}.{suffix}")).data.toList

private def compareJob (dir : System.FilePath) (id : Nat) (s : Subject) (g : Goal)
    (inspect : Nat → Bytes → Option Evidence) : IO Unit := do
  let label := String.fromUTF8! s.entry.toByteArray
  let some p := emitProofGraph s g | throw (IO.userError s!"{label}: synthesis")
  let pin ← loadBytes dir id "pin"
  let proof ← loadBytes dir id "detached"
  let raw ← loadBytes dir id "okc"
  let bill ← loadBytes dir id "bill"
  unless pin == p.job.consumerPin && proof == p.proof do
    throw (IO.userError s!"{label}: fixed proof graph statement or detached derivation")
  let some checked := checkGraph workCap pin proof | throw (IO.userError s!"{label}: proof graph refused")
  let b := checked.state.batch
  let some d := Codec.pack .D b.ticks (pin,proof) | throw (IO.userError s!"{label}: Codec D")
  let some meter := Codec.reserve .D b.ticks (some .D) none d | throw (IO.userError s!"{label}: meter")
  unless meter.rows == b.rows && meter.ticks == b.ticks && meter.frames == 1 &&
      bill == [b.rows,b.ticks,d.1.length,d.2.length].flatMap (Cert.le 8) &&
      packD b.ticks s g == some raw do
    throw (IO.userError s!"{label}: accounting, transport or OKC1 bytes")
  let some e := inspect b.ticks raw | throw (IO.userError s!"{label}: consumer replay")
  let other := {s with candidate := s.candidate ++ [1]}
  unless e.residual.isEmpty && e.inputs == (pin,proof) &&
      (inspect (b.ticks-1) raw).isNone && (replay b.ticks other g raw).isNone do
    throw (IO.userError s!"{label}: residual, undercharge or subject mutation")
  let kind := match g with
    | .selectors .. => "selectors"
    | .column _ ps => s!"{ps.length}->{(intern ps).length}"
  IO.println s!"{label} {kind}: {b.rows} rows, {b.ticks} ticks, D {d.1.length}+{d.2.length}"

private def structured (dir : System.FilePath) : IO Unit := do
  for (k,i) in Structured.slices.zipIdx do
    let some s := Structured.subject k | throw (IO.userError "admission")
    for compact in [false,true] do
      let id := 2*i+compact.toNat
      compareJob dir id s (Structured.goal k compact) (Structured.inspect k compact)
      let other := match k with
        | .ascii => some Structured.Slice.flag
        | .le => some Structured.Slice.be
        | _ => none
      if let some peer := other then
        let raw ← loadBytes dir id "okc"
        unless (Structured.inspect peer compact workCap raw).isNone do
          throw (IO.userError "different subject accepted an identical residual")

private def boundary (dir : System.FilePath) : IO Unit := do
  let mut lanes : Bytes := []
  for w in [8,16,32,64] do
    let mask := 2^w-1
    let logic := [Structured.unsigned .bitXor w mask w 16,Structured.unsigned .bitNot w 16 w 0]
    let shifts := [Structured.BitOp.shlWrap,.shrWrap,.shlChecked,.shrChecked].flatMap fun op =>
      [Structured.unsigned op w mask 8 1,Structured.unsigned op w 1 8 w]
    lanes := lanes ++ (logic ++ shifts).flatMap Structured.index
  unless lanes == (← IO.FS.readBinFile (dir / "lanes")).data.toList do
    throw (IO.userError "typed unsigned operation or shift-count mode")
  let schema : Boundary.Schema := ⟨[.u8,.u8],.optionByte,false⟩
  let invalid : List Bytes := [[],[0,9],[1],[2,9],[1,9,0]]
  unless invalid.all (fun v => (Boundary.observe schema (.normal v)).isNone) &&
      (Boundary.optionByte [0]).join.isNone && (Boundary.observe schema (.fail [9])).isNone &&
      (Boundary.observe schema (.trap 1 2)).isNone &&
      (Boundary.capture schema [.u16 57,.u8 251]).isNone &&
      (Boundary.capture schema [.u8 57]).isNone do throw (IO.userError "typed boundary")
  let o : Boundary.Object := ⟨8,3,5,true,[9,1,2]⟩
  let v : Boundary.View := ⟨8,3,5,1,2,1⟩
  unless Boundary.loadPair o v 0 .little == some 513 &&
      Boundary.loadPair o v 0 .big == some 258 &&
      (Boundary.loadPair o v 1 .little).isNone &&
      (Boundary.loadPair o v 0 .little 2).isNone &&
      (Boundary.loadPair o {v with ticket:=6} 0 .little).isNone &&
      (Boundary.remaining o v (2^64-1) 0 0).isNone &&
      (Boundary.remaining o v 2 0 0).isSome &&
      (Boundary.remaining o v 0 2 3).isNone do throw (IO.userError "view guard")
  IO.println "Typed boundaries: 40 lane results matched; malformed tags, inactive payload and invalid spans refused"

private def framing (dir : System.FilePath) : IO Unit := do
  let ports : List Boundary.FieldPort := [⟨3,6,1,0⟩,⟨5,8,2,1⟩]
  let nodes : List Row := [{op:=0},{op:=1},{op:=1,a:=1},{op:=1,a:=2},{op:=7},
    {op:=2,a:=1,b:=2},{op:=3,a:=5},{op:=9,a:=6,b:=1},{op:=4,a:=5},{op:=9,a:=8,b:=2}]
  let facts : List Row := [{op:=38,a:=4,b:=7},{op:=38,a:=4,b:=9}]
  let pin := Job.singlePin (nodes ++ Boundary.frameNodes 3 10 ports ++ [({op:=17,a:=4,b:=16} : Row)])
  let suffix := Boundary.frameProof 4 10 2 ports
  let proof := Job.singleProof (facts ++ suffix ++ [({op:=31,a:=4} : Row)])
  let bad := (← IO.FS.readBinFile (dir / "frame.bad")).data.toList
  unless suffix.length == 3 && pin == (← IO.FS.readBinFile (dir / "frame.pin")).data.toList &&
      proof == (← IO.FS.readBinFile (dir / "frame.ok")).data.toList &&
      verdict workCap pin proof == some [] && (checkGraph workCap pin bad).isNone do
    throw (IO.userError "Report frame or changed proof dependency")
  IO.println "Report sparse frame: 2 field equalities + 3 framing facts; wrong dependency refused"

private def normalized (dir : System.FilePath) : IO Unit := do
  for (k,i) in Normalized.examples.zipIdx do
    let some s := Normalized.subject k | throw (IO.userError "normalized admission")
    let g := Normalized.goal k
    compareJob dir (16+i) s g (Normalized.inspect k)
    let .column _ (p::ps) := g | throw (IO.userError "empty column")
    let some last := ps.getLast? | throw (IO.userError "missing last pair")
    let bad := Goal.column false ((p.1,last.2)::ps)
    let some q := emitProofGraph s bad | throw (IO.userError "failed to quote altered equation")
    let raw ← loadBytes dir (16+i) "okc"
    unless p.1 != last.2 && (checkGraph workCap q.job.consumerPin q.proof).isNone &&
        (replay workCap s bad raw).isNone do
      throw (IO.userError "unequal normalized equation")

open Structured in
private def differences : List (Structured.Slice × String × String × Bytes × Bytes) :=
  let gif := position (bytes "GIF89a")
  let nibble := fun (x : Option Nat) => Boundary.tagged (x.map UInt8.ofNat)
  let code := fun i => [UInt8.ofNat i]
  let dash := fun edge sep => index (some (1 - (skip (fun c => decide
    (c.toNat ≤ edge ∧ (c.toNat = 32 ∨ c.toNat = sep))) [45]).length))
  let asciiTest := fun x y lo hi =>
    flagByte (decide (x = y ∨ bxor 8 x y = 32 ∧ lo ≤ bor 8 x 32 ∧ bor 8 x 32 ≤ hi))
  let flagRef := Cert.le 8 (masked 16 / 16)
  let le := Cert.le 2 (Boundary.word16 .little 1 2)
  let be := Cert.le 2 (Boundary.word16 .big 1 2)
  [(.gif,"alternate=56","GIF89a",flagByte (sigRef 6 gif),flagByte (sigNew 6 gif 56)),
   (.nibble,"byte<57","57,251",nibble (packedRef 57 251),nibble (packedNew 57 251 56 251)),
   (.nibble,"mode=250","65,251",nibble (packedRef 65 251),nibble (packedNew 65 251 57 250)),
   (.report,"!strict","0,1,0,true",code (exitRef 0 1 0 true),code (exitNew 0 1 0 false)),
   (.report,"4,3,5","0,1,0,false",code (exitRef 0 1 0 false),code (exitNew 1 0 0 false)),
   (.pattern,"x>=45","-;0;space",index (matchEnd false "-" 0 " "),dash 44 45),
   (.pattern,"literal=46","-;0;space",index (matchEnd false "-" 0 " "),dash 45 46),
   (.ascii,"first=96","64,96",flagByte (decide (lower 64 = lower 96)),asciiTest 64 96 96 122),
   (.ascii,"last=121","90,122",flagByte (decide (lower 90 = lower 122)),asciiTest 90 122 97 121),
   (.flag,"divisor=8","16",flagRef,Cert.le 8 (masked 16 / 8)),
   (.flag,"checked=3","16",flagRef,Cert.le 8 (shift false 64 16 3 % 2)),
   (.flag,"wrap=2","16",flagRef,Cert.le 8 (shift false 64 16 2 % 2)),
   (.le,"be","1,2",le,be),(.be,"le","1,2",be,le)]

private def distinguish (dir : System.FilePath) : IO Unit := do
  unless differences.length == 14 do throw (IO.userError "missing mutation")
  for ((k,edit,witness,l,r),i) in differences.zipIdx 21 do
    let some base := Structured.subject k | throw (IO.userError "missing subject")
    let s := {base with candidate := Structured.bytes edit, released := Structured.bytes edit,
                        linked := base.linked ++ [Structured.bytes witness]}
    let ps := (l.length,r.length) :: List.zip (l.map UInt8.toNat) (r.map UInt8.toNat)
    let some p := emitProofGraph s (.column true ps) | throw (IO.userError "mutation quotation")
    let pin ← loadBytes dir i "pin"
    let proof ← loadBytes dir i "detached"
    unless l != r && l == (← loadBytes dir i "left") && r == (← loadBytes dir i "right") &&
        (← loadBytes dir i "subject") == Cert.descriptor p.job.expected [] &&
        pin == p.job.consumerPin && proof == p.proof && (checkGraph workCap pin proof).isNone &&
        (packD workCap s (.column true ps)).isNone do throw (IO.userError s!"mutation {i}")
  IO.println "Refused: 14 differing outcomes, 5 altered classes, 21 subject edits, 4 equal-pin swaps, 21 short budgets"

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  let slots ← match args with
    | [] => pure none
    | [path] => pure (some (System.FilePath.mk path))
    | _ => throw (IO.userError "expected at most one slots_of source directory")
  fixtures dir slots
  boundary dir
  framing dir
  structured dir
  normalized dir
  distinguish dir
