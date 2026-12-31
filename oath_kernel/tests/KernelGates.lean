import OathKernel

/- From lean/ after lake build OathKernel:
     lake env lean -s65536 --run ../oath_kernel/tests/KernelGates.lean

   Parity exercises the v33 links and independent quotations, the scale
   cases, both transport reservations and the v33 job/certificate checks.
   The second driver exercises shared subgraphs, both grant boundaries
   and mutations with fresh checksums. Every input comes from Blood. -/
open OathKernel OathKernel.GraphCheck

-- The v33 verdict still requires all exposed laws in the consumer's world.
example {r : BIR.Review} {c : BIR.Capture} {ds : Bytes} {t : BIR.Receipt}
    (ok : BIR.inspect r c ds = some t) (η : Relations)
    (laws : Holds t.evidence.reg t.evidence.root η) :
    Job.Adequacy (BIR.assemble r t.plan t.quotation η) ∧
      ∀ x, BIR.Required r x → BIR.ClaimAt r t.plan x := by
  obtain ⟨accepted,claim⟩ := (BIR.inspect_sound ok).2.2 η laws
  exact ⟨accepted.adequate,claim⟩

private def driver := r#"
namespace oath_kernel

fn save(name: str, x: Streams) needs { std.sys.Fs } fails { std.sys.IoError } {
    std.sys.Fs.write_atomic("$name.pin",x.pin.view_of())?
    std.sys.Fs.write_atomic("$name.proof",x.proof.view_of())?
}

fn controls() -> bool needs { std.sys.Fs } fails { std.sys.IoError, std.Malformed } {
    let (j,x) = advance_boundary(false)?
    let (k,y) = advance_boundary(true)?
    let z = over_local_limit(x)
    let full = 18446744073709551615u64
    let book = advance_book()
    let large: Vec<Leaf> = [expected_leaf(1,1,1,2)]
    large.append_copy(book)
    let dag = share_graphs(j.expected,x,k.expected,y) ?? return false
    let want = CertReport { mask: full, residual: book.clone() }
    if dag.pool.len() != 2 || dag.left.steps[0].index != dag.right.steps[0].index ||
        grant_frame(x) != .Conditional(full) || grant_frame(z) != .Refused ||
        check_graph(WORK_CAP,z.pin.view_of(),z.proof.view_of()) != .Refused ||
        check_graph(2663,y.pin.view_of(),y.proof.view_of()) != .Accepted(large.clone()) ||
        check_shared(j,2572,dag.pool,dag.left,book) != .Some(want.clone()) ||
        check_shared(k,2663,dag.pool,dag.right,large).is_some() ||
        check_shared(k,2663,dag.pool,dag.right,book).is_some() { return false }
    save("all",x)?
    save("extra",y)?
    save("over",z)?
    save("first",dag.pool[0])?
    save("second",dag.pool[1])?
    let bytes = encode_cert(j,j.expected,2572,x.proof.view_of(),book) ?? return false
    if check_cert_standalone(j,j.expected,2572,bytes.view_of(),book) != .Some(move want) ||
        check_cert_standalone(j,j.expected,2572,bytes.view_of(),large).is_some() { return false }
    std.sys.Fs.write_atomic("all.okc",bytes.view_of())?
    for i in [0u64,4,13,21,53,85,bytes.len()-33] {
        let bad = bytes.clone()
        bad[i] ^= 1
        if check_cert_standalone(j,j.expected,2572,bad.view_of(),book).is_some() { return false }
        reseal(mut bad)
        if check_cert_standalone(j,j.expected,2572,bad.view_of(),book).is_some() { return false }
        std.sys.Fs.write_atomic("mutation.$i",bad.view_of())?
    }
    let a = advance_two_frames(sample_advance()?)
    let w = Streams { pin: move a.pin, proof: move a.proof }
    let l = Job { expected: advance_subject(), consumer_pin: w.pin.clone(), root: w.pin.view_of()[240..1280].to_vec() }
    let r = l.clone()
    r.expected.external_policy = std.bytes.of_str("Advance: slots 0 and 63")
    let shared = share_graphs(l.expected,w,r.expected,w) ?? return false
    let f = expected_leaf(1,0,16,28)
    let g = expected_leaf(1,63,16,28)
    let b: Vec<Leaf> = [g,expected_leaf(1,1,16,28),f]
    if shared.pool.len() != 2 ||
        check_shared(l,3681,shared.pool,shared.left,[f,g]) != .Some(CertReport { mask: 3, residual: [f,g] }) ||
        check_shared(r,3681,shared.pool,shared.right,b) != .Some(CertReport { mask: 5, residual: [f,g] }) ||
        check_shared(l,3681,shared.pool,shared.right,[f,g]).is_some() ||
        check_shared(r,3681,shared.pool,shared.left,b).is_some() { return false }
    save("same",w)?
    save("start",shared.pool[0])?
    save("end",shared.pool[1])?
    true
}

pub fn main() -> u8 needs { std.sys.Fs } {
    if controls() ?? false { 0 } else { 1 }
}
"#

private def produce (dir : System.FilePath) : IO Unit := do
  let base : System.FilePath := "../oath_kernel"
  for f in ["kernel/check","kernel/compute","kernel/data","kernel/graph","kernel/job",
            "kernel/rules","kernel/substitution","codec","encode","cert","share",
            "tests/job_tests","tests/graph_samples_tests","tests/graph_cases_tests",
            "tests/encode_tests","tests/cert_tests","tests/share_tests"] do
    let file := (f.replace "/" "_" |>.replace "_tests" "") ++ ".blood"
    IO.FS.writeBinFile (dir / file) (← IO.FS.readBinFile (base / (f ++ ".blood")))
  IO.FS.writeFile (dir / "package.blood")
    "Package { name: \"kernel_gates\", version: \"0.9.0\", toolchain: \"0.0.28\", caps: [.Fs] }\n"
  IO.FS.writeFile (dir / "main.blood") driver
  let out ← IO.FS.withTempDir fun db => IO.Process.output {
    cmd := "blood", args := #["run","oath_kernel.main"], cwd := some dir,
    env := #[("BLOOD_DB",some db.toString)]}
  unless out.exitCode == 0 do throw (IO.userError s!"Blood grant controls: {out.stdout}{out.stderr}")

private def load (dir : System.FilePath) (name : String) : IO Bytes := do
  return (← IO.FS.readBinFile (dir / name)).data.toList

private def streams (dir : System.FilePath) (name : String) : IO Codec.Streams := do
  return (← load dir (name ++ ".pin"),← load dir (name ++ ".proof"))

private def localGrant (x : Codec.Streams) (p : Nat) :=
  let pin := (x.1.drop 14).take (2+13*p)
  let cert := [80,2,low p,high p] ++ pin ++ x.2.drop 2
  check (p + Cert.uint x.2 0 2) pin cert

private def grants (dir : System.FilePath) : IO Unit := do
  let x ← streams dir "all"
  let y ← streams dir "extra"
  let z ← streams dir "over"
  let pool := #[← streams dir "first",← streams dir "second"]
  let s := Job.Advance.subject
  let t := {s with externalPolicy := Job.Advance.bytes "advance: additional locked clause"}
  let book : Cert.Book := (List.range 64).map fun i => ⟨0,i,1,2⟩
  let large : Cert.Book := ⟨1,1,1,2⟩ :: book
  let j : JobAdapter.ByteJob := ⟨s,x.1,(x.1.drop 16).take (13*69)⟩
  let k : JobAdapter.ByteJob := ⟨t,y.1,(y.1.drop (x.1.length+8)).take (13*7)⟩
  let a : Share.Route := ⟨s,[⟨[71,3,1,0,0,0,1,0],0⟩]⟩
  let b : Share.Route := ⟨t,[⟨[71,3,1,0,0,0,2,0],0⟩,⟨[],1⟩]⟩
  let want : Cert.Report := ⟨2^64-1,book⟩
  unless localGrant x 69 == .conditional want.mask && localGrant z 70 == .refused &&
      verdict 2572 x.1 x.2 == some book && verdict 2663 y.1 y.2 == some large &&
      (checkGraph workCap z.1 z.2).isNone && Share.expand_shared pool a == some x &&
      Share.expand_shared pool b == some y &&
      Share.check_shared ⟨j,2572,book⟩ pool a == some want &&
      (Share.check_shared ⟨j,2571,book⟩ pool a).isNone &&
      (Share.check_shared ⟨k,2663,large⟩ pool b).isNone &&
      (Share.check_shared ⟨k,2663,book⟩ pool b).isNone do
    throw (IO.userError "64/65 local declaration or global book boundary")
  let raw ← load dir "all.okc"
  let some cert := Cert.decode_cert raw | throw (IO.userError "OKC1 decode")
  unless Cert.encode_cert j s 2572 x.2 book == some raw && Cert.wire cert == raw &&
      Cert.check_cert_standalone j s 2572 raw book == some want &&
      (Cert.check_cert_standalone j s 2572 raw large).isNone &&
      (Cert.check_cert_standalone j s 2572 raw book.reverse).isNone &&
      (Cert.check_cert_standalone j s 2571 raw book).isNone do
    throw (IO.userError "OKC1 round-trip, order or resource charge")
  for i in [0,4,13,21,53,85,raw.length-33] do
    let bad := raw.set i (raw.getD i 0 ^^^ 1)
    let data := bad.take (bad.length-32)
    let sealed ← load dir s!"mutation.{i}"
    unless sealed == data ++ Cert.digest data &&
        (Cert.check_cert_standalone j s 2572 bad book).isNone &&
        (Cert.check_cert_standalone j s 2572 sealed book).isNone do
      throw (IO.userError s!"OKC1 mutation at {i}")
  IO.println s!"Advance: mask={want.mask}, bytes={raw.length}, 65th grant refused, 7 mutations refused before and after resealing"

private def sharing (dir : System.FilePath) : IO Unit := do
  let x ← streams dir "same"
  let pool := #[← streams dir "start",← streams dir "end"]
  let s := Job.Advance.subject
  let t := {s with externalPolicy := Job.Advance.bytes "Advance: slots 0 and 63"}
  let root := (x.1.drop 240).take 1040
  let a : Share.Route := ⟨s,[⟨[71,3,2,0,0,0,1,0],0⟩,⟨[1,0,1,0,0,0],1⟩]⟩
  let b := {a with subject := t}
  let f : Leaf := ⟨1,0,16,28⟩
  let g : Leaf := ⟨1,63,16,28⟩
  let l : Share.Consumer := ⟨⟨s,x.1,root⟩,3681,[f,g]⟩
  let r : Share.Consumer := ⟨⟨t,x.1,root⟩,3681,[g,⟨1,1,16,28⟩,f]⟩
  unless Share.expand_shared pool a == some x && Share.expand_shared pool b == some x &&
      Share.check_shared l pool a == some ⟨3,[f,g]⟩ &&
      Share.check_shared r pool b == some ⟨5,[f,g]⟩ &&
      (Share.check_shared r pool a).isNone && (Share.check_shared l pool b).isNone &&
      (Share.check_shared {r with book := [f]} pool b).isNone do
    throw (IO.userError "shared residual, subject or book isolation")
  IO.println "Advance: two shared frames, ordered slots [0,63], independent masks 3 and 5, subject swaps refused"

def main : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := "lean", args := #["-s65536","-DwarningAsError=true","--run","../oath_kernel/tests/Parity.lean"]}
  unless (← child.wait) == 0 do throw (IO.userError "Proof graph differential replay failed")
  IO.FS.withTempDir fun dir => do
    produce dir
    grants dir
    sharing dir
  IO.println "Kernel certification gates passed: v33 inspect, proof graph scale and charges, Codec C/D reservations, byte-level job and certificate correspondence"
