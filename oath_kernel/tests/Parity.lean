import OathKernel.Codec

/- From lean/: lake build OathKernel
               lake env lean --run ../oath_kernel/tests/Parity.lean

   Only the temporary native test driver has file capabilities. Run both
   checkers on the same literal streams and compare ordered residuals. -/
open OathKernel OathKernel.GraphCheck

private def driver := r#"
namespace oath_kernel

fn emit(name: str, a: GraphInput, budget: u64) needs { std.sys.Fs } fails { std.sys.IoError } {
    std.sys.Fs.write_atomic("$name.pin", a.pin.view_of())?
    std.sys.Fs.write_atomic("$name.proof", a.proof.view_of())?
    let result = check_graph(budget, a.pin.view_of(), a.proof.view_of())
    let out: Vec<u8> = []
    match result {
        .Refused => out.push(0)
        .Accepted(leaves) => {
            out.push(1)
            for l in leaves {
                for n in [l.frame, l.slot, l.subject, l.statement_ref] { out.push_u32_le(n.to_u32()) }
            }
        }
    }
    std.sys.Fs.write_atomic("$name.result", out.view_of())?
}

fn compact(name: str, a: GraphInput, budget: u64) -> bool
    needs { std.sys.Fs } fails { std.sys.IoError }
{
    emit(name, a, budget)?
    for version in [CODEC_C, CODEC_D] {
        let b = compact_sample(version, a)
        let .Some(r) = reserve_graph(budget, b.pin.view_of(), b.proof.view_of()) else { return false }
        if r.ticks != budget || check_compact(budget, a.pin.view_of(), b.pin.view_of(),
            b.proof.view_of()) != check_graph(budget, a.pin.view_of(), a.proof.view_of()) { return false }
        std.sys.Fs.write_atomic("$name.$version.pin", b.pin.view_of())?
        std.sys.Fs.write_atomic("$name.$version.proof", b.proof.view_of())?
    }
    true
}

fn fixtures() -> bool needs { std.sys.Fs } fails { std.sys.IoError, std.Malformed } {
    let a = sample_advance()?
    let grants = advance_two_slots(a)
    let local = grants.pin.view_of()[14..16 + 13 * 80]
    let cert: Vec<u8> = [80, 2, 80, 0]
    cert.push_bytes(local)
    cert.push_bytes(grants.proof.view_of()[2..])
    if check_frame(local, cert.view_of(), 87) != .Conditional((1u64 << 63) + 1) { return false }
    if !compact("advance", a, 72)? || !compact("valid", sample_valid_id_opt3()?, 5613)? ||
        !compact("grants", grants, 2408)? || !compact("diamond", sample_diamond_3_leaves()?, 4682)? {
        return false
    }
    emit("short", a, 71)?
    for i in 0..5 {
        let c = size_case(i)?
        emit(c.name, c.input, c.budget)?
    }
    emit("connected", scale_input(.Connected)?, SCALE_TICKS)?
    emit("missing", scale_input(.Missing)?, SCALE_TICKS)?
    emit("subject", scale_input(.OtherSubject)?, SCALE_TICKS)?
    emit("spare", scale_input(.Spare)?, SCALE_TICKS + 71)?
    emit("bad_spare", scale_input(.BadSpare)?, SCALE_TICKS + 71)?
    true
}

pub fn main() -> u8 needs { std.sys.Fs } {
    if fixtures() ?? false { 0 } else { 1 }
}
"#

private def produce (dir : System.FilePath) : IO Unit := do
  let base : System.FilePath := "../oath_kernel"
  for file in #["kernel/check","kernel/compute","kernel/data","kernel/graph","kernel/job",
                "kernel/rules","kernel/substitution","codec","tests/graph_samples_tests",
                "tests/graph_cases_tests","tests/scale_tests","tests/codec_tests"] do
    let target := dir / (file.replace "/" "_" |>.replace "_tests" "" |>.append ".blood")
    IO.FS.writeBinFile target (← IO.FS.readBinFile (base / (file ++ ".blood")))
  IO.FS.writeFile (dir / "package.blood")
    "Package { name: \"oath_kernel_parity\", version: \"0.9.0\", toolchain: \"0.0.28\", caps: [.Fs] }\n"
  IO.FS.writeFile (dir / "main.blood") driver
  let r ← IO.FS.withTempDir fun db => IO.Process.output {
    cmd := "blood",args := #["run","oath_kernel.main"], cwd := some dir,
    env := #[("BLOOD_DB",some db.toString)]}
  unless r.exitCode == 0 do throw (IO.userError s!"Blood differential: {r.stdout}{r.stderr}")

private def loadBytes (dir : System.FilePath) (name : String) : IO Bytes := do
  return (← IO.FS.readBinFile (dir / name)).data.toList

private def streams (dir : System.FilePath) (name : String) : IO Codec.Streams := do
  return (← loadBytes dir (name ++ ".pin"),← loadBytes dir (name ++ ".proof"))

private def encodeLeaf (l : Leaf) : Bytes :=
  [l.frame,l.slot,l.subject,l.statementRef].flatMap fun n =>
    [low n,high n,low (n / 65536),high (n / 65536)]

private def compareCodec (dir : System.FilePath) (name : String) (budget : Nat)
    (x : Codec.Streams) (e : Evidence) : IO Unit := do
  for v in [Codec.Version.C,.D] do
    let y ← streams dir s!"{name}.{Codec.tag v}"
    unless Codec.pack v budget x == some y && Codec.expand v budget y == some x &&
        (Codec.checkCompact v budget x.1 y).map Evidence.residual == some e.residual &&
        (Codec.expand v (budget-1) y).isNone &&
        (Codec.expand v budget (y.1,y.2 ++ [0])).isNone &&
        (Codec.expand v budget (44::y.1.tail,y.2)).isNone &&
        (Codec.expand v budget (y.1,[1,0,42])).isNone do
      throw (IO.userError s!"{name}: compact tag {Codec.tag v}")
    if name == "advance" then
      unless (Codec.pack v budget (x.1.set 17 1,x.2)).isNone do
        throw (IO.userError "nonzero omitted field")
      if Codec.tag v == 29 then
        for bad in [[128,128,4],[128,128,128,1],[128],[255,128],[128,0],[255,0],[128,129,0]] do
          unless (Codec.expand v budget (y.1,1::0::31::bad)).isNone do
            throw (IO.userError "noncanonical unsigned LEB128")
    IO.println s!"{name} tag={Codec.tag v} bytes={y.1.length}+{y.2.length}"

private def compareGraph (dir : System.FilePath) (name : String) (budget : Nat)
    (accept : Bool) (compact := false) : IO Unit := do
  let x ← streams dir name
  let blood ← loadBytes dir (name ++ ".result")
  let answer := checkGraph budget x.1 x.2
  unless answer.isSome == accept do throw (IO.userError s!"{name}: unexpected Lean verdict")
  let some e := answer | do
    unless blood == [0] do throw (IO.userError s!"{name}: Blood accepted")
    IO.println s!"{name}: refused"
    return
  unless blood == 1 :: e.residual.flatMap encodeLeaf do throw (IO.userError s!"{name}: residuals")
  if compact then compareCodec dir name budget x e
  if name == "grants" then
    let pin := (x.1.drop 14).take (2 + 13*80)
    let cert := [80,2,80,0] ++ pin ++ x.2.drop 2
    unless check 87 pin cert == .conditional (2^63+1) do throw (IO.userError "grant mask")
  let bill := e.state.batch
  let marks := demand e.reg.net e.root
  let mut frames := 0
  let mut count := 0
  for i in [:e.reg.net.size] do
    if marks[i]? == some true then
      if let some vertex := e.reg.net[i]? then
        frames := frames + 1
        count := count + vertex.frame.publicRows.length + vertex.proof.length
  if name == "connected" || name == "spare" then
    let extra := if name == "spare" then 1 else 0
    unless frames == 1057 && count == 132192 && bill.rows == count + 55 * extra &&
        e.reg.net.size == frames + extra && e.residual.isEmpty && bill.ticks == budget &&
        bill.ticks == price e.plan.parts e.proofs && (checkGraph (budget-1) x.1 x.2).isNone do
      throw (IO.userError s!"{name}: demand or charge")
  IO.println s!"{name}: frames={frames}/{e.reg.net.size} rows={count}/{bill.rows} ticks={bill.ticks} leaves={e.residual.length}"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  produce dir
  for (name,ticks) in [("advance",72),("valid",5613),("grants",2408),("diamond",4682)] do
    compareGraph dir name ticks true true
  compareGraph dir "short" 71 false
  for (name,accept) in [("local_65535",true),("local_65536",false),
      ("frames_4096_rows_262144",true),("rows_262145",false),("frames_4097",false)] do
    compareGraph dir name workCap accept
  compareGraph dir "connected" 256225 true
  compareGraph dir "missing" 256225 false
  compareGraph dir "subject" 256225 false
  compareGraph dir "spare" 256296 true
  compareGraph dir "bad_spare" 256296 false
