import Lean.Data.Json
import Oath.BIR.KernelWire
import OathKernel.Codec
import OathKernel.Dependent.Graph

/- From lean/:
   lake build OathKernel Oath.BIR.KernelWire
   lake env lean -s65536 --run ../kernel/tests/Corpus.lean /path/to/bloath

   Use a Blood 0.0.30 installation with its sealed store and bridge files.
   The installed frontend supplies only the linked obligation templates.
   Build the producer and consumer from this checkout in a temporary workspace.
   OKS1 carries the separate elaborated syntax to Lean, never a verdict.
   Check every linked example against its own target and oath hash. -/
open OathKernel OathKernel.GraphCheck

private def driver := r#"
namespace oath.math

fn candidate(name: str, linked: bool) -> oath.proof.GraphCandidate needs { std.sys.Fs }
    fails { oath.proof.Diagnostic, oath.surface.BadFrame, std.sys.IoError, std.Malformed }
{
    let b = Sources {}
    if !linked {
        b.load("math/$name.proof",true)?
        return oath.proof.elaborate_graph(b.imports,b.texts)?
    }
    b.load("math/loops.proof",true)?
    let lib = oath.proof.elaborate_graph(b.imports,b.texts)?.graph
    let n = 0u64
    for m in lib { n += m.spec.entries.len() }
    let parts = oath.proof.regroup(lib,[n-lib[lib.len()-1].spec.entries.len(),n])?
    let s = Sources { texts: ["",""], imports: [oath.proof.Imports { name: "machine" },
        oath.proof.Imports { name: "loops", deps: [0] }] }
    s.fixed.insert("machine",0)
    s.fixed.insert("loops",1)
    let goal = std.sys.Fs.read_text("$name.goal")?
    let draft = s.clone()
    draft.imports.push(oath.proof.Imports { name: "goal", deps: [1] })
    draft.texts.push(goal.replace("import loops",""))
    let spec = oath.proof.elaborate_graph(draft.imports,draft.texts,true,.Some(parts[0].clone()),.Some(parts[1].clone()))?
    s.attach("$name/$name.proof","loops")?
    oath.proof.elaborate_graph(s.imports,s.texts,false,.Some(parts[0].clone()),.Some(parts[1].clone()),
        .None,.None,spec.graph[2].spec)?
}

fn compare(name: str, linked: bool) needs { std.sys.Fs, std.sys.Stdio }
    fails { oath.proof.Diagnostic, oath.surface.BadFrame, std.sys.IoError, std.Malformed }
{
    let c = candidate(name,linked)?
    let f = oath.proof.encode_graph(c.graph)?
    std.sys.Fs.write_atomic("$name.oks",f.statements.view_of())?
    std.sys.Fs.write_atomic("$name.okp",f.evidence.view_of())?
    let d = oath.proof.lower_graph(c.graph,.D)?
    let cert = graph_certificate(d)
    let pair = open_graph_certificate(cert.view_of())?
    let report = graph_cert_report(Request { action: "certify", file: name.clone(), proof_graph: true, codec: "d" },
                            pair,.Some(c.graph.clone()))?
    let p = pair.pin.view_of()
    let q = pair.proof.view_of()
    let x = oath_kernel.expand_graph(report.ticks,p,q) ?? fail std.Malformed { at: 0 }
    let _ = oath.proof.replay_lowered_graph(x.pin.view_of(),x.proof.view_of(),.None,report.ticks)?
    if oath_kernel.check_graph(report.ticks-1,x.pin.view_of(),x.proof.view_of()) != .Refused {
        fail std.Malformed { at: 1 }
    }
    std.sys.Fs.write_atomic("$name.pin",x.pin.view_of())?
    std.sys.Fs.write_atomic("$name.payload",x.proof.view_of())?
    std.sys.Fs.write_atomic("$name.d.pin",p)?
    std.sys.Fs.write_atomic("$name.d.payload",q)?
    if linked {
        // Change just the conjunction at the first frame's domain to
        // disjunction. This frame is checked even when not used by the root.
        let u = x.pin[10].to_u64() + 256*x.pin[11].to_u64()
        let domain = 16+13*(u-1)
        if x.pin[domain] != 10 { fail std.Malformed { at: domain } }
        x.pin[domain] = 11
        if oath_kernel.check_graph(oath_kernel.WORK_CAP,x.pin.view_of(),x.proof.view_of()) != .Refused {
            fail std.Malformed { at: domain }
        }
        std.sys.Fs.write_atomic("$name.changed.pin",x.pin.view_of())?
        x.pin[domain] = 10
        // Change just the final application rule, keeping its arity.
        let last = x.proof.len()-26
        if x.proof[last] != 67 { fail std.Malformed { at: last } }
        x.proof[last] = 65
        if oath_kernel.check_graph(oath_kernel.WORK_CAP,x.pin.view_of(),x.proof.view_of()) != .Refused {
            fail std.Malformed { at: last }
        }
        std.sys.Fs.write_atomic("$name.changed.payload",x.proof.view_of())?
    }
    std.sys.Stdio.write_out(std.json.encode(report))?
}

pub fn corpus() -> u8 needs { std.sys.Env, std.sys.Fs, std.sys.Stdio } {
    let args = std.os.args()
    try { compare(args[0],args.len() == 2)? } catch {
        oath.surface.BadFrame { why } => { std.sys.Stdio.write_err_bytes(why) ?? (); return 1 }
        oath.proof.Diagnostic { message, .. } => { std.sys.Stdio.write_err_bytes(message) ?? (); return 1 }
        _ => return 2
    }
    0
}
"#

private def invoke (cwd : System.FilePath) (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO String := do
  let r ← IO.Process.output {cmd,args,cwd := some cwd,env}
  unless r.exitCode == 0 do throw (IO.userError s!"{cmd} {args}: {r.stdout}{r.stderr}")
  return r.stdout

private def build (dir db : System.FilePath) : IO Unit := do
  let _ ← invoke ".." "cp" #["-R","math","kernel","proof","proofcli",dir.toString]
  IO.FS.createDir (dir / "driver")
  IO.FS.createDir (dir / "bin")
  IO.FS.writeFile (dir / "workspace.blood") r#"
Workspace { toolchain: "0.0.30", members: ["kernel","proof","proofcli","driver"] }
"#
  IO.FS.writeFile (dir / "driver/package.blood") r#"
Package {
    name: "oath_corpus"
    version: "0.9.0"
    entry: "corpus.main"
    caps: [.Env, .Fs, .Stdio]
    deps: [Dep { name: "oath_math", caps: [.Env, .Fs, .Stdio] }]
}
"#
  IO.FS.writeFile (dir / "driver/main.blood") r#"
namespace corpus
pub fn main() -> u8 needs { std.sys.Env, std.sys.Fs, std.sys.Stdio } { oath.math.corpus() }
"#
  IO.FS.writeFile (dir / "proofcli/corpus.blood") driver
  let _ ← invoke dir "blood" #["build","corpus.main","-o","bin/corpus"]
    #[("BLOOD_DB",some db.toString),("BLOOD_STD_STORE",none)]

private def goal (dir : System.FilePath) (frontend name : String) : IO Unit := do
  let _ ← invoke ".." "cp" #["-R","release-examples/ecosystem/" ++ name,dir.toString]
  let lock ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / name / "oath.lock")))
  let entry ← IO.ofExcept (do (← lock.getObjVal? "entries").getArrVal? 0)
  let target ← IO.ofExcept (entry.getObjValAs? String "function")
  let hash ← IO.ofExcept (do (← entry.getObjVal? "signature").getObjValAs? String "oath_hash")
  let text ← invoke (dir / name) frontend #["prove",".",target,"--dump-obligations","--json"]
    #[("BLOOD_DB",some (dir / ".." / "linked-db").toString)]
  let j ← IO.ofExcept (Lean.Json.parse text)
  let g ← IO.ofExcept (j.getObjValAs? String "goals")
  unless (← IO.ofExcept (j.getObjValAs? String "verdict")) == "OBLIGATIONS" &&
      (← IO.ofExcept (j.getObjValAs? String "oath_hash")) == hash &&
      (← IO.ofExcept (j.getObjValAs? String "target")) == target && g.startsWith "import loops\n" do
    throw (IO.userError s!"{name}: expected the linked entry goal")
  IO.FS.writeFile (dir / (name ++ ".goal")) g

private def check (dir : System.FilePath) (name : String) (linked : Bool) : IO Unit := do
  let file := fun ext => dir / (name ++ "." ++ ext)
  let bytes := fun ext => do pure (← IO.FS.readBinFile (file ext)).data.toList
  let args := if linked then #[name,"linked"] else #[name]
  let report ← IO.ofExcept (Lean.Json.parse (← invoke dir (dir / "bin/corpus").toString args))
  let some g := Oath.BIR.KernelWire.decodeOKS1 (← bytes "oks") | throw (IO.userError s!"{name}: invalid OKS1")
  let some rawOkp := Oath.BIR.KernelWire.openOKP1 (← bytes "okp") | throw (IO.userError s!"{name}: invalid OKP1")
  let some _ := Oath.BIR.KernelWire.expandStreams workCap rawOkp | throw (IO.userError s!"{name}: invalid compact streams")
  let x := (← bytes "pin",← bytes "payload")
  let d := (← bytes "d.pin",← bytes "d.payload")
  let some (_, e) := Oath.BIR.KernelWire.replayRaw workCap x.1 x.2 (some g)
    | throw (IO.userError s!"{name}: Lean refused")
  let t := e.state.batch.ticks
  let count := d.1.length + d.2.length
  unless e.residual.isEmpty && (checkGraph (t-1) x.1 x.2).isNone &&
      Codec.pack .D t x == some d && Codec.expand .D t d == some x &&
      (← IO.ofExcept (report.getObjValAs? (List String) "axioms")).isEmpty do
    throw (IO.userError s!"{name}: residual, budget or Codec D mismatch")
  let values := [("modules",e.plan.parts.length),("frames",e.reg.net.size),
    ("rows",e.state.batch.rows),("ticks",t),("pin_bytes",x.1.length),
    ("payload_bytes",x.2.length),("codec_d_bytes",count),("residual_leaves",e.residual.length)]
  for (key,n) in values do
    unless (← IO.ofExcept (report.getObjValAs? Nat key)) == n do throw (IO.userError s!"{name}: {key} mismatch")
  if linked then
    let pin ← bytes "changed.pin"
    let changed ← bytes "changed.payload"
    let some first := e.reg.net[0]? | throw (IO.userError "empty graph")
    let j := 16+13*first.req.domain
    let i := x.2.length-26
    unless x.1[j]? == some 10 && pin == x.1.set j 11 && (checkGraph workCap pin x.2).isNone &&
        x.2[i]? == some 67 && changed == x.2.set i 65 &&
        (checkGraph workCap x.1 changed).isNone do
      throw (IO.userError s!"{name}: mutation mismatch")
    let renamed := g.modify 0 fun m =>
      {m with spec := m.spec.modify 0 fun decl => {decl with name := "changed"}}
    if (Oath.BIR.KernelWire.replayRaw workCap x.1 x.2 (some renamed)).isSome then
      throw (IO.userError s!"{name}: accepted a different declaration")
  IO.println (name ++ " " ++ String.intercalate " " (values.map fun (k,n) => s!"{k}={n}"))

def main (args : List String) : IO Unit := IO.FS.withTempDir fun root => do
  let [exe] := args | throw (IO.userError "expected the path to bloath")
  let frontend ← IO.FS.realPath exe
  let dir := root / "workspace"
  IO.FS.createDir dir
  build dir (root / "db")
  for name in ["foundations","addition","order","unsigned","loops","words","invariants",
               "radix","mersenne","combined"] do
    check dir name false
  for name in ["varint_len","ilog","slots_of","value_size","frame_samples"] do
    goal dir frontend.toString name
    check dir name true
