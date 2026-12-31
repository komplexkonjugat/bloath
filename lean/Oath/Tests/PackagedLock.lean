import Lean.Data.Json
import Oath.BIR.Pin
import Oath.X64.Replay.Validate
import Oath.Wasm.Replay.Validate

/- From lean/ after building oath-replay, with OATH_BLOOD pointing at
   blood-oath: lake env lean --run Oath/Tests/PackagedLock.lean
   Generate the proof and links in a copy of each real package. The
   replay process itself has no compiler or producer on PATH. -/
open Oath
open Oath.Source (bytes)
open System (FilePath)

private def raw (b : List Nat) : ByteArray := ⟨(b.map Nat.toUInt8).toArray⟩
private def digest (b : List Nat) := (sha256 (raw b)).data.toList.map UInt8.toNat

private def read (file : FilePath) : IO (List Nat) := do
  return (← IO.FS.readBinFile file).data.toList.map UInt8.toNat

private def reseal (text : String) : IO String := do
  let [head,_] := text.splitOn ",\"checksum\":" | throw (IO.userError "lock checksum")
  let [_,body] := head.splitOn "\"entries\":" | throw (IO.userError "lock entries")
  let checksum := BIR.Pin.hex (sha256 ("oath.lock.v1\n" ++ body).toUTF8)
  return head ++ ",\"checksum\":\"" ++ checksum ++ "\"}\n"

-- Check the diagnostic as well as the exit code: a stale digest or a
-- pin mismatch must not mask a failure to inspect the lock itself.
private def exercise (dir : FilePath) (arch symbol snapshot hash : String) : IO Unit := do
  let cmd := (← IO.FS.realPath ".lake/build/bin/oath-replay").toString
  let args := #[s!"--{arch}-ground","pin","bundle"]
  let run := fun (args : Array String) => IO.Process.output {
    cmd,args,cwd := some dir,inheritEnv := false,env := #[("PATH",some "/nonexistent")]}
  let good ← run args
  unless good.exitCode == 0 && good.stdout == s!"CHECKED {arch}-ground {symbol} structural fresh\n" do
    throw (IO.userError s!"{symbol} {arch}: {good.stdout}{good.stderr}")
  let bundle := dir / "bundle"
  let refuse := fun (reason : String) => do
    let bad ← run (args.push "--cached")
    unless bad.exitCode == 1 && bad.stdout.isEmpty && bad.stderr == s!"REJECTED ({arch}-ground): {reason}\n" do
      throw (IO.userError s!"{symbol} {arch}: expected {reason}, got {bad.stdout}{bad.stderr}")
  let lock := bundle / "oath.lock"
  let ref := bundle / "reference.bir"
  let original ← IO.FS.readBinFile ref
  -- The implementation has the same signature but a different linked name.
  IO.FS.writeBinFile ref (← IO.FS.readBinFile (bundle / "original.bir"))
  refuse "reference signature"
  IO.FS.writeBinFile ref original
  IO.FS.writeFile lock (snapshot.replace "import loops" "import changed")
  refuse "invalid oath.lock"
  IO.FS.writeFile lock (← reseal (snapshot.replace "while " "invalid "))
  refuse "baseline source"
  IO.FS.writeFile lock (← reseal (snapshot.replace "\"proofs\":[{" "\"proofs\":[{\"extra\":1,"))
  refuse "lock signature"
  let other := BIR.Pin.hex (sha256 hash.toUTF8)
  IO.FS.writeFile lock (← reseal (snapshot.replace hash other))
  IO.FS.writeFile (bundle / "oath.hash") other
  refuse "reference oath hash"
  IO.println s!"Checked {arch} packaged reference {symbol}, name, proof snapshot, baseline and oath hash"

private def packageTest (app : String) (name symbol : String) : IO Unit := IO.FS.withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let pkg := dir / "pkg"
  IO.FS.createDir pkg
  let src : FilePath := "../release-examples/ecosystem" / name
  for f in ← src.readDir do
    IO.FS.writeBinFile (pkg / f.fileName) (← IO.FS.readBinFile f.path)
  let blood := fun (args : Array String) => IO.Process.run {
    cmd := app,args,cwd := some pkg,env := #[("BLOOD_DB",some (dir / "db").toString)]}
  let output ← blood #["prove",".",symbol,"--emit-bir","--out","../graph.ogp","--json"]
  let report ← IO.ofExcept (Lean.Json.parse output)
  let hash ← IO.ofExcept (report.getObjValAs? String "oath_hash")
  let snapshot ← IO.FS.readFile (pkg / "oath.lock")
  let reference ← read (dir / "graph.ref.bir")
  let host ← read (dir / "graph.bir")
  let statements ← read (dir / "graph.ogs")
  let file := name ++ ".blood"
  let source : Source.Selection := ⟨.linux64,⟨bytes "example",[bytes "example",bytes symbol]⟩,
    [("package.blood",← read (pkg / "package.blood"))],[(file,← read (pkg / file))]⟩
  let verified : Ground.GroundGate.Pair := ⟨host,host,[]⟩
  for (arch,target) in [("native","x86_64-unknown-linux-gnu"),("wasm","wasm32-unknown-unknown")] do
    let root := dir / arch
    discard <| blood #["build",".","--target",target,"--release","--opt","3","--translation",
      "--lto","off","--compare",root.toString]
    let lib ← read (root / "0-release.bir")
    let release : Ground.GroundGate.Pair := ⟨lib,← read (root / "0-optimized.bir"),[]⟩
    let header := s!"{arch}-ground-v1\ncompose\nexample:example.{symbol}\n{symbol}\n64\nstructural\nreference\npackage.blood\n{file}\n"
    let mut files := [("selection",bytes header),("source.0",← read (pkg / "package.blood")),
      ("source.1",← read (pkg / file)),("oath.lock",bytes snapshot),("oath.hash",bytes hash),
      ("reference.bir",reference),("statements.ogs",statements),("original.bir",host),
      ("edited.bir",host),("batch",[]),("release.bir",lib),("optimized.bir",release.candidate)]
    IO.FS.createDir (root / "bundle")
    IO.FS.createDir (root / "pin")
    if arch == "native" then
      let lock : X64.Replay.Lock := ⟨bytes snapshot,hash,statements,reference,.u64,.u64,⟨0,2^64-1⟩,0⟩
      let p : X64.Replay.Pin := ⟨source,[],symbol,[64],X64.Replay.compiler,some lock,
        ⟨verified,release⟩,X64.Replay.contract,.structural,#[],none⟩
      let some (elf,_) := X64.LLVM.Fallback.emit p.key | throw (IO.userError "native emission")
      files := [("toolchain",p.toolchain),("installation",p.installation),("entry.so",elf.toList.map UInt8.toNat)] ++ files
    else
      let lock : Wasm.Replay.Lock := ⟨bytes snapshot,hash,statements,reference,.u64,.u64,⟨0,2^64-1⟩,0⟩
      let p : Wasm.Replay.Pin := ⟨source,symbol,[64],Wasm.Replay.compiler,some lock,
        ⟨verified,release⟩,Wasm.Replay.contract,.structural,← read (root / "baseline.wasm"),[],none⟩
      let some (wasm,_) := Wasm.LLVM.Fallback.emit p.key | throw (IO.userError "Wasm emission")
      files := [("toolchain",p.toolchain),("installation",p.installation),
        ("baseline.wasm",p.baseline),("entry.wasm",wasm)] ++ files
      let p := {p with file := wasm}
      IO.FS.writeBinFile (root / "bundle/digests") (raw (p.measure "compose" digest).flatten)
    for (path,b) in files do
      for part in ["pin","bundle"] do IO.FS.writeBinFile (root / part / path) (raw b)
    IO.FS.writeBinFile (root / "bundle/proof.ogp") (← IO.FS.readBinFile (dir / "graph.ogp"))
    exercise root arch symbol snapshot hash

def main : IO Unit := do
  let app ← IO.FS.realPath ((← IO.getEnv "OATH_BLOOD").getD "../build/bin/blood-oath")
  packageTest app.toString "varint_len" "pb_varint_len"
  packageTest app.toString "ilog" "ilog"
