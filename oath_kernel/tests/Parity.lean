import OathKernel.Codec
import OathKernel.Cert
import OathKernel.BIR.Refusal
import OathKernel.BIR.VisitRefusal
import OathKernel.GroundBridge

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
        if r.ticks != budget || r.pin_bytes != a.pin.len() || r.proof_bytes != a.proof.len() ||
            reserve_graph(budget-1,b.pin.view_of(),b.proof.view_of()).is_some() ||
            check_compact(budget, a.pin.view_of(), b.pin.view_of(),
            b.proof.view_of()) != check_graph(budget, a.pin.view_of(), a.proof.view_of()) { return false }
        let bill: Vec<u8> = []
        for n in [r.pin_bytes,r.proof_bytes,r.frames,r.rows,r.ticks] { bill.push_u64_le(n) }
        std.sys.Fs.write_atomic("$name.$version.bill", bill.view_of())?
        std.sys.Fs.write_atomic("$name.$version.pin", b.pin.view_of())?
        std.sys.Fs.write_atomic("$name.$version.proof", b.proof.view_of())?
    }
    true
}

fn role(tag: u8, bytes: Vec<u8>) -> Vec<u8> {
    let v: Vec<u8> = [tag]
    v.push_bytes(bytes.view_of())
    move v
}

// Compare the two independently constructed subjects, field by field.
// The closed stride claim has no linked bytes. Each Report fixture
// has exactly one Bir33 profile. Neither supplies edit coordinates.
fn fields(s: Subject) -> Vec<u8> {
    let profile: Vec<u8> = match s.target {
        .Bir33(p) => p.clone()
        .SourceFragment => [0]
        _ => return []
    }
    if s.edits.len() != 0 { return [] }
    let out: Vec<u8> = []
    out.push_u64_le(s.linked.len())
    for v in s.linked { out.push_u64_le(v.len()); out.push_bytes(v.view_of()) }
    for v in [profile.clone(), s.entry.clone(), s.original.clone(), s.candidate.clone(), s.released.clone(),
              s.domain.clone(), s.observation.clone(), s.external_policy.clone()] {
        out.push_u64_le(v.len())
        out.push_bytes(v.view_of())
    }
    move out
}

// Exercise the producer's three entry points against the separately
// constructed job. Authorize the expanded payload again for each codec.
fn produce_graph(j: Job, m: Vec<PublicModule>, budget: u64,
                 permit: |Leaf| -> bool) -> Option<GraphInput> {
    let x = emit_graph(budget,j,m) ?? return .None
    let verdict = check_job(j,j.expected,budget,x.pin.view_of(),x.proof.view_of(),permit)
    if verdict is .Refused { return .None }
    for (mode,tag) in [(Transport.C,CODEC_C),(Transport.D,CODEC_D)] {
        let packed = emit_graph(budget,j,m,mode) ?? return .None
        if packed.pin[0] != tag { return .None }
        let y = expand_graph(budget,packed.pin.view_of(),packed.proof.view_of()) ?? return .None
        if y != x || check_job(j,j.expected,budget,y.pin.view_of(),y.proof.view_of(),permit) != verdict {
            return .None
        }
    }
    .Some(GraphInput { pin: move x.pin, proof: move x.proof })
}

fn bir(name: str, kind: u8, ext: bool, mismatch: bool = false) -> bool
    needs { std.sys.Fs } fails { std.sys.IoError }
{
    let n = std.bytes.of_str("oath_input:hdr.bucket_upper_us")
    let original = std.sys.Fs.read("base.bir")?
    let candidate = std.sys.Fs.read("$name.bir")?
    let linked: Vec<Vec<u8>> = [role(0, n), role(1, original)]
    if kind != 0 { linked.push(role(2, n)); linked.push(role(3, candidate)) }
    let domain: Vec<u8> = [64]
    domain.push_u64_le(0)
    domain.push_u64_le(18446744073709551615)
    domain.push_u64_le(0)
    let observation: Vec<u8> = [64u8, kind]
    if kind == 2 { for v in [256u64, 257, 255] { observation.push_u64_le(v) } }
    let s = Subject {
        target: .Bir33(role(1, std.bytes.of_str("x86_64-unknown-linux-gnu"))), entry: move n,
        linked: move linked, original: move original, edits: [], candidate: candidate.clone(),
        released: move candidate, domain: move domain, observation: move observation,
        external_policy: if ext { [1, 7] } else { [] },
    }
    let pair = kind == 1
    let c = BirCase { pair, external: ext, low: !mismatch, high: !mismatch }
    let .Some(j) = encode_job(s, c.modules()) else { return false }
    let leaf = expected_leaf(0, 0, 1, 4)
    let expected: GraphVerdict = if mismatch { .Refused } else if ext { .Accepted([leaf]) } else { .Accepted([]) }
    let ticks = 19u64 + (if pair { 1165 } else { 0 }) + (if ext { 37 } else { 0 })
    let a = if mismatch {
        // The producer refuses, then both kernels must also refuse a
        // valid Pair proof transplanted under the changed public columns.
        if emit_graph(ticks,j,c.modules()) is .Some { return false }
        let m = BirCase { pair, external: ext }.modules()
        let other = encode_job(s,m) ?? return false
        let x = emit_graph(ticks,other,m) ?? return false
        GraphInput { pin: j.consumer_pin.clone(), proof: move x.proof }
    } else { produce_graph(j,c.modules(),ticks,|l| ext && l == leaf) ?? return false }
    if check_job(j, s, ticks, a.pin.view_of(), a.proof.view_of(), |l| ext && l == leaf) != expected {
        return false
    }
    if check_job(j, s, ticks, a.pin.view_of(), a.proof.view_of(), |_l| false) !=
        (if ext { GraphVerdict.Refused } else { expected.clone() }) { return false }
    if pair {
        let swap = s.clone()
        swap.linked[1] = s.linked[3].clone()
        swap.linked[3] = s.linked[1].clone()
        if check_job(j, swap, ticks, a.pin.view_of(), a.proof.view_of(), |_l| true) != .Refused { return false }
    }
    let changed = s.clone()
    changed.original = std.sys.Fs.read("changed.bir")?
    if check_job(j, changed, ticks, a.pin.view_of(), a.proof.view_of(), |_l| true) != .Refused { return false }
    let narrow = s.clone()
    narrow.domain[9] = 0
    if check_job(j, narrow, ticks, a.pin.view_of(), a.proof.view_of(), |_l| true) != .Refused { return false }
    let subject = fields(j.expected)
    std.sys.Fs.write_atomic("$name.subject", subject.view_of())?
    std.sys.Fs.write_atomic("$name.root", j.root.view_of())?
    let book: Vec<Leaf> = if ext { [leaf] } else { [] }
    if mismatch {
        if encode_cert(j,s,ticks,a.proof.view_of(),book).is_some() { return false }
    } else {
        let bytes = encode_cert(j,s,ticks,a.proof.view_of(),book) ?? return false
        let report = CertReport { mask: if ext { 1 } else { 0 }, residual: book.clone() }
        if check_cert_standalone(j,s,ticks,bytes.view_of(),book) != .Some(move report) ||
            check_cert_standalone(j,changed,ticks,bytes.view_of(),book).is_some() { return false }
        std.sys.Fs.write_atomic("$name.okc",bytes.view_of())?
    }
    j.root[0] = 1
    if check_job(j, s, ticks, a.pin.view_of(), a.proof.view_of(), |_l| true) != .Refused { return false }
    if mismatch { emit(name, a, ticks)?; return true }
    compact(name, a, ticks)?
}

fn visit_link(mut links: Vec<Vec<u8>>, method: u8, entry: str, wire: Vec<u8>, helper: str) {
    links.push(role(method,std.bytes.of_str(entry)))
    links.push(wire.clone())
    if helper == "" { links.push([]) } else { links.push(role(1,std.bytes.of_str(helper))) }
}

fn visits(c: VisitCase, file: str, entry: str, method: u8, helper: str = "",
          other: str = "", target: str = "", kind: u8 = 0, leaf: str = "", accept: bool = true) -> bool
    needs { std.sys.Fs } fails { std.sys.IoError }
{
    let name = c.name
    let left = std.sys.Fs.read("$file.bir")?
    let right = if other == "" { left.clone() } else { std.sys.Fs.read("$other.bir")? }
    let links: Vec<Vec<u8>> = []
    visit_link(mut links,method,entry,left,helper)
    if other != "" { visit_link(mut links,kind,target,right,leaf) }
    let s = Subject {
        target: .Bir33(role(2,std.bytes.of_str("x86_64-unknown-linux-gnu"))),
        entry: std.bytes.of_str(entry), linked: move links, original: move left, edits: [],
        candidate: right.clone(), released: move right, domain: c.domain(),
        observation: [c.width,if other == "" { 0u8 } else { 1u8 }], external_policy: [],
    }
    let m = c.modules() ?? return false
    let j = encode_job(s,m) ?? return false
    let ticks = c.ticks()
    let subject = fields(s)
    std.sys.Fs.write_atomic("$name.subject",subject.view_of())?
    std.sys.Fs.write_atomic("$name.root",j.root.view_of())?
    if !accept {
        if emit_graph(ticks,j,m) is .Some { return false }
        let rows = visit_proof(m[0].frames[0]) ?? return false
        let proof = encode_payloads([move rows]) ?? return false
        let wrong = GraphInput { pin: j.consumer_pin.clone(), proof: move proof }
        if check_job(j,s,ticks,wrong.pin.view_of(),wrong.proof.view_of(),|_l| false) != .Refused {
            return false
        }
        return compact(name,wrong,ticks)?
    }
    let x = produce_graph(j,m,ticks,|_l| false) ?? return false
    if !compact(name,x,ticks)? { return false }
    let changed = s.clone()
    changed.domain[changed.domain.len()-8] ^= 1
    if check_job(j,changed,ticks,x.pin.view_of(),x.proof.view_of(),|_l| false) != .Refused {
        return false
    }
    // Replace the first selector computation with reflexivity. Repack
    // this malformed proof independently, including the changed arity.
    x.proof[15] = 36
    if check_job(j,s,ticks,x.pin.view_of(),x.proof.view_of(),|_l| false) != .Refused { return false }
    compact("${name}_bad",x,ticks)?
}

fn visit_fixtures() -> bool needs { std.sys.Fs } fails { std.sys.IoError } {
    let n = "oath_input:example.pb_varint_len"
    let search = "example:example.binary_search"
    let mid = "example:example.midpoint_u32"
    visits(varint_case("varint"),"varint_loop",n,1,"","varint_mask",n)? &&
    visits(varint_case("off_loop"),"varint_loop",n,1,"","varint_off",n,1,"",false)? &&
    visits(varint_case("short_loop"),"varint_loop",n,1,"","varint_mask",n,0,"",false)? &&
    visits(search_case("search"),"binary_search",search,3,mid,"binary_search_alt",
        "example:example.binary_search_alt",3,"example:example.midpoint_alt")? &&
    visits(search_case("bounds"),"binary_search",search,3,mid,"missing_bounds",
        "example:example.missing_bounds",3,mid,false)? &&
    visits(diff_case(),"first_diff","example:example.first_diff",3)? &&
    visits(midpoint_case(),"midpoint_u32",mid,0)? &&
    visits(recursive_case(),"recede","example:demo.recede",2)?
}

fn fixtures() -> bool needs { std.sys.Fs } fails { std.sys.IoError, std.Malformed } {
    if !visit_fixtures()? { return false }
    let .Some(j) = encode_job(advance_subject(), locked_modules()) else { return false }
    let g = produce_graph(j,locked_modules(),1164,|l| l == expected_leaf(0,0,1,2)) ?? return false
    if !compact("locked", g, 1164)? { return false }
    let w = stride_claim()
    let m = word_modules(w) ?? return false
    let job = encode_job(stride_subject(),m) ?? return false
    let stride = produce_graph(job,m,WORD_TICKS,|_l| false) ?? return false
    let subject = fields(job.expected)
    std.sys.Fs.write_atomic("stride.subject",subject.view_of())?
    std.sys.Fs.write_atomic("stride.root",job.root.view_of())?
    if !compact("stride",stride,WORD_TICKS)? { return false }
    w.result ^= 1u64 << 56
    let wrong = word_modules(w) ?? return false
    let other = encode_job(job.expected,wrong) ?? return false
    if emit_graph(WORD_TICKS,other,wrong) is .Some { return false }
    emit("stride_off",GraphInput { pin: move other.consumer_pin, proof: move stride.proof },WORD_TICKS)?
    if !bir("base", 0, false)? || !bir("pair", 1, false)? || !bir("point", 2, false)? ||
        !bir("conditional", 1, true)? || !bir("unequal", 1, false, true)? { return false }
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

/- The hex files contain complete standalone Report links from Blood 0.0.28
   using the same single-file checkout as the compiler tests. Each extracted
   function has public visibility and namespace hdr or token.

   mcroydon/bloodwrk@753c173 pkg/stats/hdr.blood:66 bucket_upper_us
     base keeps TOTAL_BUCKETS = 2816. pair folds the increment into 129,
     point drops it, and changed sets the named constant to 2815.
   joshp123/reframe360@3268767 src/complaints.blood:334 is_digit
   jimmystridh/agent-fx-blood@0a6014a pkg/server/log.blood:59 can_be_repeated
   Coobyk/bzapfast@8101be4 blood/src/chat_export.blood:153 is_control
   Coobyk/bzapfast@8101be4 blood/src/app_p3.blood:819 home_asks_older
   0xZKnw/trellis@5e4273a desktop/app/lab/activity_model.blood:29 act_pressure_from_level

   varint_loop and varint_mask are the reference and replacement from
   release-examples/ecosystem/varint_len (adonm/bloodgate@38ebc8b,
   cache_store.blood:37). varint_off starts the count at 2. The remaining
   visit fixtures are complete Blood 0.0.28 links of the entries in
   examples/{binary_search,first_diff,midpoint,recede}.blood. The Library
   images carry the original helpers and their own slot and call tables. -/
private def fixture (name : String) : IO ByteArray := do
  let path := s!"../oath_kernel/tests/v33/{name}.hex"
  let hex := (← IO.FS.readFile path).replace "\n" ""
  unless !hex.isEmpty && hex.length % 2 == 0 &&
      hex.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError s!"bad fixture {path}")
  let digit := fun (c : UInt8) => if c ≤ 57 then c-48 else c-87
  let h := hex.toUTF8
  let mut result := ByteArray.empty
  for i in [:h.size:2] do result := result.push (16 * digit h[i]! + digit h[i+1]!)
  return result

private def produce (dir : System.FilePath) : IO Unit := do
  for name in ["base","pair","point","changed","conditional","unequal"] do
    let src := if name == "conditional" then "pair" else if name == "unequal" then "point" else name
    IO.FS.writeBinFile (dir / (name ++ ".bir")) (← fixture src)
  for name in ["varint_loop","varint_mask","varint_off","binary_search","binary_search_alt",
               "missing_bounds","first_diff","midpoint_u32","recede"] do
    IO.FS.writeBinFile (dir / (name ++ ".bir")) (← fixture name)
  let base : System.FilePath := "../oath_kernel"
  for file in #["kernel/check","kernel/compute","kernel/data","kernel/graph","kernel/job",
                "kernel/rules","kernel/substitution","codec","cert","encode","emit","visits","word","tests/word_tests",
                "tests/graph_samples_tests","tests/visit_tests",
                "tests/graph_cases_tests","tests/scale_tests","tests/codec_tests",
                "tests/job_tests","tests/encode_tests","tests/bir_tests"] do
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
    let some bill := Codec.reserve v budget (some v) none y
      | throw (IO.userError s!"{name}: compact reservation")
    let blood ← loadBytes dir s!"{name}.{Codec.tag v}.bill"
    unless bill.fixed == Codec.size x && bill.compact == Codec.size y &&
        bill.rows == e.state.batch.rows && bill.frames == e.reg.net.size &&
        bill.ticks == e.state.batch.ticks && bill.ticks == budget &&
        blood == [x.1.length,x.2.length,bill.frames,bill.rows,bill.ticks].flatMap (Cert.le 8) &&
        (Codec.reserve v (budget-1) (some v) none y).isNone do
      throw (IO.userError s!"{name}: expanded bytes, frames, rows or ticks")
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

section
open OathKernel.BIR

private def bytes (s : String) := s.toUTF8.data.toList

private def fields (s : Subject) : Bytes :=
  match s.target,s.edits with
  | .sourceFragment,[] | .bir33 _,[] =>
    let profile := match s.target with | .bir33 p => p | _ => [0]
    octets s.linked.length ++
      (s.linked ++ [profile,s.entry,s.original,s.candidate,s.released,s.domain,
        s.observation,s.externalPolicy]).flatMap fun b => octets b.length ++ b
  | _,_ => []

-- Independently quote the source fragment, including every bit of its
-- subject. The claim is for this saturated word, before the final % 127.
private def strideRows (answer : Nat) : List Row := Id.run do
  let x := 2^64-1
  let mask : Nat := 0x0102_0408_1020_4081
  let mut rs : Array Row := #[{op:=0},{op:=2},{op:=7}]
  let mut words := #[]
  for w in [x,7,mask] do
    let mut tail := 0
    for j in [:64] do
      rs := rs.push {op:=2,a:=(w.testBit (63-j)).toNat,b:=tail}
      tail := rs.size-1
    words := words.push tail
  rs := rs.push {op:=2,a:=words[1]!,b:=words[2]!}
  rs := rs.push {op:=2,a:=words[0]!,b:=rs.size-1}
  let subject := rs.size-1
  let mut l := 0
  let mut r := 0
  for j in [:64] do
    let i := 63-j
    rs := rs.push {op:=5,a:=(mask.testBit i).toNat,c:=((x >>> 7).testBit i).toNat}
    rs := rs.push {op:=2,a:=rs.size-1,b:=l}
    l := rs.size-1
    rs := rs.push {op:=2,a:=(answer.testBit i).toNat,b:=r}
    r := rs.size-1
  rs := rs.push {op:=9,a:=l,b:=r}
  return (rs.push {op:=17,a:=2,b:=rs.size-1,c:=subject}).toList

private def checkStride (dir : System.FilePath) : IO Unit := do
  let mask : Nat := 0x0102_0408_1020_4081
  let result := ((2^64-1) >>> 7) &&& mask
  let rows := strideRows result
  let candidate := bytes "0x0102_0408_1020_4081"
  let s : Subject := ⟨.sourceFragment,bytes "example.pb_varint_len",[],
    bytes "(x >> 7) & 0x0102_0408_1020_4081",[],candidate,candidate,
    bytes "x = 0xFFFF_FFFF_FFFF_FFFF",bytes "u64",[]⟩
  let job : JobAdapter.ByteJob := ⟨s,Job.singlePin rows,body rows⟩
  let x ← streams dir "stride"
  let wrong ← streams dir "stride_off"
  let ticks := 1041
  unless result == mask && x.1 == job.consumerPin && job.root == (← loadBytes dir "stride.root") &&
      fields s == (← loadBytes dir "stride.subject") &&
      wrong == (Job.singlePin (strideRows (result ^^^ 2^56)),x.2) do
    throw (IO.userError "wrong stride subject or word quotation")
  compareGraph dir "stride" ticks true true
  compareGraph dir "stride_off" ticks false
  let checkBytes := fun (p : Codec.Streams) =>
    JobAdapter.checkJob job s ticks p.1 p.2 (fun _ => false)
  unless (checkBytes x).map Evidence.residual == some [] && (checkBytes wrong).isNone do
    throw (IO.userError "wrong stride job verdict")
  for v in [Codec.Version.C,.D] do
    let y ← streams dir s!"stride.{Codec.tag v}"
    unless ((Codec.expand v ticks y).bind checkBytes).map Evidence.residual == some [] do
      throw (IO.userError "compact stride job failed")

private def key (name : String) (wire : Bytes) (input result : B)
    (provider : Option Bytes := none) : BaseKey :=
  ⟨bytes "x86_64-unknown-linux-gnu",⟨bytes ("oath_input:" ++ name),wire⟩,
    input,result,⟨0,input.bound-1⟩,0,provider⟩

-- A byte-level fixture for this producer. The consumer can check any valid
-- derivation of the public statements; it never consults this test log.
private def payload (paired ext : Bool) : Bytes :=
  let law : Row := if ext then {op:=32,a:=2,b:=4} else {op:=34,a:=2,b:=2}
  let base := Job.singleProof [{op:=36,a:=2,b:=3},law,{op:=65,a:=2,b:=5,d:=1},{op:=31,a:=2}]
  if !paired then base else base ++ Job.singleProof [
    {op:=32,a:=2,b:=5},{op:=36,a:=2,b:=7},{op:=36,a:=2,b:=12},{op:=36,a:=2,b:=13},
    {op:=71,a:=2,b:=16,c:=2,d:=3},{op:=65,a:=2,b:=17,c:=1,d:=4},
    {op:=65,a:=2,b:=18,d:=5},{op:=31,a:=6}]

private def checkScalar (dir : System.FilePath) (name : String) (kind : Nat)
    (ext unequal : Bool) : IO Unit := do
  let wire ← loadBytes dir "base.bir"
  let candidate ← loadBytes dir (name ++ ".bir")
  let k := key "hdr.bucket_upper_us" wire .u64 .u64 (if ext then some [7] else none)
  let other := { k.original with bytes := candidate }
  let role := match kind with
    | 0 => Role.base
    | 1 => .pair other
    | _ => .point other 256 257 255
  let r : Review := ⟨k,role⟩
  let x ← streams dir name
  let c : Capture := ⟨r.subject,bindings r,x.1⟩
  let some p := derive r c.subject | throw (IO.userError s!"{name}: derive")
  let q := quote r p
  unless x.2 == payload r.role.paired ext && fields c.subject == (← loadBytes dir (name ++ ".subject")) &&
      q.Valid && q.pin == x.1 && body q.root == (← loadBytes dir (name ++ ".root")) &&
      p.reference.image.consts.map (named p.reference.image) == [some 2816] &&
      replay k p.reference 256 == some 257 &&
      replay k p.implementation 256 == some (if kind == 2 || unequal then 255 else 257) do
    throw (IO.userError s!"{name}: wrong role, constant, public bytes or execution")
  let ticks := 19 + (if kind == 1 then 1165 else 0) + (if ext then 37 else 0)
  compareGraph dir name ticks (!unequal) (!unequal)
  let checked := inspect r c x.2
  if unequal then
    unless checked.isNone do throw (IO.userError "inequivalent Pair accepted")
    return
  let some t := checked | throw (IO.userError s!"{name}: inspect")
  let expected := if ext then [site] else []
  unless t.evidence.residual == expected && t.admission == 0 &&
      t.evidence.inputs == x && t.evidence.last.frame.publicRows == q.root do
    throw (IO.userError s!"{name}: wrong support or admission")
  let packet : GroundBridge.Packet := ⟨r,c,x.2⟩
  let original := raw r.other.bytes
  let batch : Oath.Ground.GroundGate.Pair := ⟨original,original,[]⟩
  let pdo := GroundBridge.authorizePDO packet (raw r.other.name) [64] batch
  unless pdo == (!ext && kind != 2) &&
      !(GroundBridge.authorizePDO packet (raw r.other.name) [32] batch) &&
      !(GroundBridge.authorizePDO packet (raw r.other.name) [64] {batch with candidate := []}) do
    throw (IO.userError s!"{name}: residual, point, ABI or PDO batch binding")
  let j := JobAdapter.describe (assemble r p q (fun _ _ => False))
  let cert ← loadBytes dir (name ++ ".okc")
  let report : Cert.Report := ⟨if ext then 1 else 0,expected⟩
  unless Cert.encode_cert j c.subject ticks x.2 expected == some cert &&
      Cert.check_cert_standalone j c.subject ticks cert expected == some report &&
      (Cert.check_cert_standalone j {c.subject with observation := []} ticks cert expected).isNone do
    throw (IO.userError s!"{name}: OKC1 subject, mask or bytes")
  IO.println s!"{name}: OKC1 bytes={cert.length} mask={report.mask}"
  for v in [Codec.Version.C,.D] do
    let y ← streams dir s!"{name}.{Codec.tag v}"
    let some z := Codec.expand v ticks y | throw (IO.userError "bad compact job")
    let replay := JobAdapter.checkJob j c.subject ticks z.1 z.2 (permit k)
    unless replay.map Evidence.residual == some expected do
      throw (IO.userError s!"{name}: changed job support under transport")
  if ext then
    let j := assemble r p q (fun _ _ => False)
    unless (JobAdapter.checkJob (JobAdapter.describe j) c.subject workCap c.pin x.2
        (fun _ => false)).isNone do throw (IO.userError "unpermitted residual")
    let first := (x.1.drop 14).take (2 + 13*8)
    let cert := [80,2,8,0] ++ first ++ ((x.2.drop 2).take (13*4))
    unless check 12 first cert == .conditional 1 do throw (IO.userError "conditional Base mask")
  if name == "pair" then
    let s := c.subject
    let changed ← loadBytes dir "changed.bir"
    let some probe := select k {k.original with bytes := changed} | throw (IO.userError "changed link")
    unless probe.image.consts.map (named probe.image) == [some 2815] do
      throw (IO.userError "wrong changed constant")
    let bad := {s with linked := [0::k.original.name,1::candidate,2::other.name,3::wire]}
    let narrow := {r with key := {k with domain := ⟨0,k.input.bound-2⟩}}
    for badCapture in [{c with subject := bad},{c with subject := {s with original := changed}},
        {c with subject := {s with domain := narrow.subject.domain}},{c with roles := c.roles.reverse},
        {c with pin := c.pin.set 16 1}] do
      unless (inspect r badCapture x.2).isNone do throw (IO.userError "accepted altered binding")
    unless (inspect narrow ⟨narrow.subject,bindings narrow,c.pin⟩ x.2).isNone &&
        (inspect r c (x.2 ++ [0])).isNone &&
        (inspect r c (x.2.set 2 35)).isNone do throw (IO.userError "accepted changed proof or interval")
    let b := JobAdapter.describe (assemble r p q (fun _ _ => False))
    for wrong in [b.root.set 0 1,83::2::b.root] do
      unless (JobAdapter.checkJob {b with root := wrong} s workCap x.1 x.2 (permit k)).isNone do
        throw (IO.userError "accepted altered or enveloped root")
  if kind == 2 then
    unless (← streams dir "base") == x do throw (IO.userError "Point did not reuse Base")
    let wrong : Review := ⟨k,.point other 256 257 257⟩
    unless (inspect wrong ⟨wrong.subject,bindings wrong,c.pin⟩ x.2).isNone do
      throw (IO.userError "false Point accepted")
  IO.println s!"{name}: admission={t.admission} named=2816 input=256 outputs=257/{(replay k p.implementation 256).getD 0}"

-- A separate spelling of the producer's fixed derivation. The consumer
-- accepts any proof of its own quotation, independently of this layout.
private def visitPayload (count : Nat) : Bytes :=
  let steps := (List.range count).flatMap fun i =>
    [({op:=38,a:=2,b:=4+3*i} : Row),{op:=65,a:=2,b:=5+3*i,c:=2*i,d:=2*i+1}]
  Job.singleProof ({op:=34,a:=2,b:=2} :: steps ++ [{op:=31,a:=2*count}])

private def checkVisits (dir : System.FilePath) (name : String) (r : Visits.Request)
    (accept := true) : IO Unit := do
  let some p := Visits.prepare r | throw (IO.userError s!"{name}: cannot recover v33 programs")
  let j := Visits.job r p
  let count := (Visits.tests r p).length
  let ticks := 11+8*count
  let expected := visitPayload count
  unless fields r.subject == (← loadBytes dir (name ++ ".subject")) &&
      body j.root == (← loadBytes dir (name ++ ".root")) do
    throw (IO.userError s!"{name}: changed visit domain, links or observation")
  for bad in (if accept then [false,true] else [false]) do
    let file := if bad then name ++ "_bad" else name
    let x ← streams dir file
    let proof := if bad then expected.set 15 36 else expected
    let yes := accept && !bad
    unless x == (j.consumerPin,proof) do throw (IO.userError s!"{file}: fixed bytes")
    compareGraph dir file ticks yes
    let check := fun (z : Codec.Streams) => Visits.inspect r r.subject z.1 z.2
    let support := if yes then some ([] : List Leaf) else none
    unless (check x).map (·.evidence.residual) == support &&
        (JobAdapter.checkJob (JobAdapter.describe j) r.subject ticks x.1 x.2
          (fun _ => false)).map Evidence.residual == support do
      throw (IO.userError s!"{file}: wrong visit inspection")
    for v in [Codec.Version.C,.D] do
      let y ← streams dir s!"{file}.{Codec.tag v}"
      unless Codec.pack v ticks x == some y && Codec.expand v ticks y == some x &&
          (Codec.checkCompact v ticks j.consumerPin y).map Evidence.residual == support &&
          ((Codec.expand v ticks y).bind check).map (·.evidence.residual) == support &&
          (Codec.expand v (ticks-1) y).isNone do
        throw (IO.userError s!"{file}: compact visit replay {Codec.tag v}")
      IO.println s!"{file} tag={Codec.tag v} bytes={y.1.length}+{y.2.length}"
  if accept then
    let wrong := {r with answer := r.answer+1}
    let absent := {r with fuel := none}
    let outside := {r with witness := .views []}
    let swapped := {r.subject with linked := r.subject.linked.reverse}
    for changed in [wrong,absent,outside] do
      unless (Visits.inspect changed changed.subject j.consumerPin expected).isNone &&
          (Visits.inspect r changed.subject j.consumerPin expected).isNone do
        throw (IO.userError s!"{name}: admitted wrong witness or missing bound")
    unless (Visits.inspect r swapped j.consumerPin expected).isNone do
      throw (IO.userError s!"{name}: swapped link roles")
  if name == "bounds" || name == "short_loop" then
    -- Both jobs admit their first point. Only a later access or visit fails.
    let failed := if name == "bounds" then p.right else p.left
    let input := if name == "bounds" then Visits.Input.views [.view none [],.u32 0]
      else .word .u64 (2^64-1)
    unless Visits.result r.result p.left p.fuel r.witness == some r.answer &&
        Visits.result r.result p.right p.fuel r.witness == some r.answer &&
        Visits.evaluate failed input p.fuel == .fault do
      throw (IO.userError s!"{name}: did not exercise a late refusal")

private def visitFixtures (dir : System.FilePath) : IO Unit := do
  let src := fun (file name : String) (kind : Visits.Method) (leaf : Option String) => do
    let wire ← loadBytes dir (file ++ ".bir")
    pure (Visits.Source.mk ⟨bytes name,wire⟩ kind (leaf.map bytes))
  let target := bytes "x86_64-unknown-linux-gnu"
  let n := "oath_input:example.pb_varint_len"
  let loop ← src "varint_loop" n .loop none
  let mask ← src "varint_mask" n .scalar none
  let off ← src "varint_off" n .loop none
  let values := [0,127,128,16384,2^64-1].map (Visits.Input.word .u64)
  let stride : Visits.Request := ⟨target,loop,some mask,.u64,some 10,values,.word .u64 0,1⟩
  checkVisits dir "varint" stride
  checkVisits dir "off_loop" {stride with candidate := some off} false
  checkVisits dir "short_loop" {stride with fuel := some 9} false
  let mid := "example:example.midpoint_u32"
  let lower ← src "binary_search" "example:example.binary_search" .readonly (some mid)
  let alt ← src "binary_search_alt" "example:example.binary_search_alt" .readonly
    (some "example:example.midpoint_alt")
  let bad ← src "missing_bounds" "example:example.missing_bounds" .readonly (some mid)
  let search := fun xs key => Visits.Input.views [.view none xs,.u32 key]
  let starts := [search [1,1] 1,search [] 0,search [0,1,2] 2,search [1,3,7,9] 10]
  let binary : Visits.Request :=
    ⟨target,lower,some alt,.u32,some 4,starts,search [1,1] 1,0⟩
  checkVisits dir "search" binary
  checkVisits dir "bounds" {binary with candidate := some bad} false
  let diff ← src "first_diff" "example:example.first_diff" .readonly none
  let compare := fun a b => Visits.Input.views [.view none a,.view none b]
  let xs := [compare [3,4] [3,5],compare [3,4,5] [3,4],compare [] [1]]
  checkVisits dir "diff" ⟨target,diff,none,.u32,some 3,xs,compare [3,4] [3,5],1⟩
  let helper ← src "midpoint_u32" mid .scalar none
  checkVisits dir "mid" ⟨target,helper,none,.u32,some 1,
    [.pair32 0 1,.pair32 3 7,.pair32 (2^32-3) (2^32-1)],.pair32 0 1,0⟩
  let recede ← src "recede" "example:demo.recede" .recursive none
  checkVisits dir "recursive" ⟨target,recede,none,.u8,some 6,
    [.word .u8 1,.word .u8 3,.word .u8 7],.word .u8 1,1⟩

private def typed (dir : System.FilePath) : IO Unit := do
  let x ← streams dir "pair"
  let cases : List (String × String × B × Nat × Nat) :=
    [("digit","is_digit",.u8,49,47),("can_be_repeated","can_be_repeated",.u16,503,505),
     ("is_control","is_control",.u32,159,160),
     ("act_pressure_from_level","act_pressure_from_level",.i64,2,2^64-1),
     ("home_asks_older","home_asks_older",.bool,1,0)]
  for (file,name,input,positive,negative) in cases do
    let k := key ("token." ++ name) (← fixture file).data.toList input .bool
    let r : Review := ⟨k,.pair k.original⟩
    let c : Capture := ⟨r.subject,bindings r,x.1⟩
    let some t := inspect r c x.2 | throw (IO.userError s!"{name}: typed inspection")
    let s := t.plan.reference
    unless replay k s positive == some 1 && replay k s negative == some 0 &&
        t.evidence.residual.isEmpty do throw (IO.userError s!"{name}: Boolean observations")
    if input == .bool then
      let bad : Review := ⟨{k with witness := 2},.base⟩
      unless (derive bad bad.subject).isNone do throw (IO.userError "Boolean 2 admitted")
    IO.println s!"{name}: {input.tag} -> bool, true/false"

end

def main : IO Unit := IO.FS.withTempDir fun dir => do
  produce dir
  visitFixtures dir
  compareGraph dir "locked" 1164 true true
  checkStride dir
  for (name,kind,ext,unequal) in [("base",0,false,false),("pair",1,false,false),
      ("point",2,false,false),("conditional",1,true,false),("unequal",1,false,true)] do
    checkScalar dir name kind ext unequal
  typed dir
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
