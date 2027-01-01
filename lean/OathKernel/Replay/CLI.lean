import OathKernel.Replay.Counter
import OathKernel.Replay.Ground

/- The statement file, optional oath hash, point parameters and ground
   selection are consumer inputs. The proof files supply no defaults for
   these inputs. The plain OKP1/OKC1 modes attest only a closed graph. -/
namespace OathKernel.Replay.CLI
open Native GraphCheck
open Oath.BIR.Generic.Immutable (Arg Inputs)
open Adequacy (octets)
set_option backward.match.sparseCases false

def graph (p : Pin) (a : Adequacy.Replay) : Bool :=
  p.check a.statement && match a.proof with
    | .inl raw => (replayNativeOKP1 p.statement a.actual a.budget raw).isSome
    | .inr raw => (replayNativeOKC1 p.statement a.actual a.budget raw).isSome

theorem checked (ok : graph p a) :
    Bound p a.statement ∧ ∃ e, ExactBinding p.statement a.actual a.budget e := by
  obtain ⟨pin,pass⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨binding pin,?_⟩
  split at pass
  · obtain ⟨e,good⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨e,(replayNativeOKP1_exact_binding good).2⟩
  obtain ⟨_,good⟩ := Option.isSome_iff_exists.mp pass
  obtain ⟨_,e,_,_,_,bound,_⟩ := replayNativeOKC1_exact_binding good
  exact ⟨e,bound⟩

def reference (c : Oath.BIR.Reference.Request) (left right : Adequacy.Program)
    (s : NativeStatement) (key : String) (a : Adequacy.Replay) :=
  let p : Pin := ⟨.reference c left.wire,s,key⟩
  p.check a.statement && Adequacy.Comparison.check c left right a

theorem compared (ok : reference c l r s key a) :
    nativeReferenceHash c l.wire s = some key ∧
      ∃ x y, Adequacy.Comparison.Result c l r a x y := by
  obtain ⟨pin,pass⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(binding pin).digest,Adequacy.native_checked_reference pass⟩

-- The selection grammar is ASCII, including the decimal point syntax.
private def chars (bs : Bytes) := bs.map (fun b => Char.ofNat b.toNat)

private def fields (s : String) (sep : UInt8) :=
  ((bytes s).splitOnP (fun c => decide (c = sep))).map (String.ofList ∘ chars)

private def unsigned (s : String) : Option Nat := do
  let ds := octets (bytes s)
  guard (ds.length ≤ 20 && ds.all (fun c => 48 ≤ c && c ≤ 57))
  let n := ds.foldl (fun n c => 10*n+(c-48)) 0
  guard (n < 2^64 ∧ toString n = s)
  return n

private def space (xs : List Char) := xs.dropWhile (·.isWhitespace)

-- Only unsigned decimal integers and one level of arrays are valid in
-- point JSON. Parse according to the linked signature, with no arbitrary
-- recursion or numeric coercions.
private def number (xs : List Char) : Option (Nat × List Char) := do
  let (digits,rest) := (space xs).span Char.isDigit
  return (← unsigned (String.ofList digits),space rest)

private def view (xs : List Char) : Option (List Nat × List Char) := do
  let '[' :: cs := space xs | none
  let mut rest := space cs
  let mut out := []
  for _ in List.range xs.length do
    if let ']' :: tail := rest then return (out.reverse,space tail)
    if !out.isEmpty then
      let ',' :: tail := rest | none
      rest := tail
    let (n,tail) ← number rest
    guard (n < 2^32)
    out := n :: out
    rest := tail
  none

private def point (report : Bool) (ts : List Oath.BIR.Ty) (text : String) : Option Inputs := do
  guard (text.utf8ByteSize ≤ 16384 ∧ ts.length ≤ 64)
  let '[' :: cs := space (chars (bytes text)) | none
  let mut rest := space cs
  let mut out := []
  for t in ts do
    if !out.isEmpty then
      let ',' :: tail := rest | none
      rest := tail
    match t with
    | .view size =>
      let (xs,tail) ← view rest
      out := Arg.view size xs :: out
      rest := tail
    | _ =>
      let (n,tail) ← number rest
      out := (if report || t == .u64 then Arg.u64 n else Arg.u32 n) :: out
      rest := tail
  let ']' :: tail := rest | none
  guard ((space tail).isEmpty && out.all Arg.valid)
  return out.reverse

-- A CLI request specifies one coordinate. A value is the consumer's
-- expected return there; "trap" asks only for a safety counterexample.
def request (wire : Bytes) (entry platform key text : String) (mode : List String) (budget : Nat) :
    Option Counter.Request := do
  let image : LoopsAdequacy.Image := ⟨bytes entry,wire⟩
  let m ← Oath.BIR.Generic.V31.decodeModule image.bytes
  let (format,ts,result) ← match mode with
    | ["--contract"] =>
      let l ← Oath.BIR.Generic.Scalar.layout m image.name
      pure (Counter.Format.contract,l.params.map Prod.snd,"trap")
    | ["--scalar",want] =>
      let l ← Oath.BIR.Generic.Scalar.layout m image.name
      let ts := l.params.map Prod.snd
      pure (.scalar ts l.result,ts,want)
    | ["--views",want] =>
      let p ← Oath.BIR.Generic.Immutable.decode image.bytes
      pure (.views p.main.result,p.main.params,want)
    | _ => none
  let inputs ← point (m.abi == .report) ts text
  let expected ← if result = "trap" then some none else some <$> unsigned result
  return {
    image,platform:=bytes platform,binding:=key,format,inputs,budget,
    domain:=fun x => decide (x = inputs),value:=fun _ => expected}

def select (web structural : Bool) (selection : String) (bir digest statements baseline : Bytes) :
    Option Ground.Pin := do
  let [profile,target,symbol,""] := fields selection 10 | none
  guard (profile = (if web then "wasm-ground-oks1" else "native-ground-oks1"))
  guard (target = "bir33" ∨ target = (if web then "wasm" else "x64"))
  let name := octets (bytes symbol)
  let letter := fun c : Nat => c == 95 || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
  guard (name.length ≤ 128 && name.head?.any letter && name.all (fun c => letter c || (48 ≤ c && c ≤ 57)) &&
    !(octets (bytes "__blood_")).isPrefixOf name)
  let m ← Oath.BIR.Generic.V31.decodeModule (octets bir)
  let [(_,name)] := m.names.filter (·.1 == m.entry) | none
  let widths ← Ground.widths m symbol
  return {
    web,bir33:=decide (target = "bir33"),symbol,entry:=name.map Nat.toUInt8,bir,digest,statements,
    widths,route:=if structural then .structural else .llvm,baseline}

private def chunks (h : IO.FS.Handle) (limit : Nat) : Nat → ByteArray → IO Bytes
  | 0,_ => throw (IO.userError "incomplete read")
  | fuel+1,acc => do
    let b ← h.read (min 65536 (limit+1-acc.size)).toUSize
    if b.isEmpty then return acc.data.toList
    if acc.size+b.size > limit then throw (IO.userError "file too large")
    chunks h limit fuel (acc ++ b)

private def read (path : System.FilePath) (limit : Nat) : IO Bytes := do
  unless (← path.symlinkMetadata).type == .file do throw (IO.userError s!"ordinary file required: {path}")
  IO.FS.withFile path .read fun h => chunks h limit (limit+1) ByteArray.empty

private def evidence (compact : Bool) (path : System.FilePath) : IO Adequacy.Proof := do
  if compact then return .okc1 (← read path (117 + 2*byteCap))
  return .okp1 (← read path (byteCap+40))

private def fuel (args : List String) : IO (Nat × List String) := do
  let n :: "--fuel" :: rest := args.reverse | return (workCap,args)
  let some budget := unsigned n | throw (IO.userError "invalid fuel")
  unless budget ≤ workCap do throw (IO.userError "fuel exceeds kernel cap")
  return (budget,rest.reverse)

private def demand (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw (IO.userError label)

private def comparison (ref impl name entry interval witness key : String)
    (s : NativeStatement) (a : Adequacy.Replay) : IO Unit := do
  let [lo,hi] := fields interval 58 | throw (IO.userError "expected L:H")
  let some [l,h,w] := [lo,hi,witness].mapM unsigned | throw (IO.userError "interval or witness")
  let left : Adequacy.Program := ⟨← read ref byteCap,100000⟩
  let right : Adequacy.Program := ⟨← read impl byteCap,100000⟩
  let some sig := left.recover (octets (bytes name)) | throw (IO.userError "reference entry")
  let [(_,input)] := sig.signature.params | throw (IO.userError "reference arity")
  let c : Oath.BIR.Reference.Request :=
    ⟨octets (bytes name),octets (bytes entry),input,sig.signature.result,⟨l,h⟩,w⟩
  demand (reference c left right s key a) "reference, oath hash or proof"

def certificate (compact : Bool) (args : List String) : IO UInt32 := do
  let (budget,pin :: proof :: opts) ← fuel args | throw (IO.userError "expected STATEMENTS.oks PROOF")
  let raw ← read pin byteCap
  let some s := decodeNativeOKS1 raw | throw (IO.userError "invalid native OKS1")
  let a : Adequacy.Replay := ⟨s.expected,budget,raw,← evidence compact proof⟩
  match opts with
  | ["--reference",ref,impl,"--reference-entry",name,"--entry",entry,
      "--domain",interval,"--witness",witness,"--expect-oath",key] =>
    comparison ref impl name entry interval witness key s a
  | _ =>
    let (role,key) ← match opts with
      | [] =>
        let some key := nativeScalarHash s | throw (IO.userError "statement identity")
        pure (Role.scalar,key)
      | ["--expect-oath",key] | ["--scalar","--expect-oath",key] => pure (.scalar,key)
      | ["--views","--expect-oath",key] => pure (.views,key)
      | ["--point","--expect-oath",key] => pure (.point,key)
      | _ => throw (IO.userError "expected [--scalar|--views|--point] --expect-oath HASH")
    demand (graph ⟨role,s,key⟩ a) "statement, digest, evidence, budget or residual"
  IO.println s!"CHECKED native {if compact then "OKC1" else "OKP1"} {pin}: residual 0"
  return 0

def counter (args : List String) : IO UInt32 := do
  let (budget,ocv :: bir :: "--entry" :: entry :: "--platform" :: platform :: "--binding" ::
      key :: "--point" :: text :: mode) ← fuel args | throw (IO.userError "expected OCV, BIR and point selection")
  let some q := request (← read bir byteCap) entry platform key text mode budget |
    throw (IO.userError "invalid linked entry, mode or point")
  demand (Counter.check q (← read ocv byteCap)) "invalid counterexample"
  IO.println s!"CHECKED native counterexample {entry} {text}"
  return 0

private def inventory (dir : System.FilePath) (count : Nat) : IO (List String) := do
  demand ((← dir.symlinkMetadata).type == .dir) "expected directory"
  let files := (← dir.readDir).toList.map (·.fileName)
  demand (files.length == count) "unexpected inventory"
  return files

def ground (web : Bool) (args : List String) : IO UInt32 := do
  let (budget,pin :: bundle :: opts) ← fuel args | throw (IO.userError "expected PIN_DIR BUNDLE_DIR")
  let (structural,rest) := match opts with
    | "--structural" :: tail => (true,tail)
    | _ => (false,opts)
  demand (decide (rest = [] ∨ rest = ["--cached"])) "expected [--structural] [--cached] [--fuel N]"
  let _ ← inventory pin 4
  let header ← read (pin ++ "/selection") 256
  demand (header.all (· < 128)) "invalid selection"
  let selection := String.ofList (chars header)
  let bir ← read (pin ++ "/optimized.bir") 4194304
  let digest ← read (pin ++ "/entry.sha256") 32
  let statements ← read (pin ++ "/statements.oks") byteCap
  let files ← inventory bundle 2
  let compact := files.any (fun file => decide (file = "proof.okc"))
  let file ← if web then read (bundle ++ "/entry.wasm") 4194304 else read (bundle ++ "/entry.so") 16777216
  -- The identity profile has one pinned image. The Wasm LLVM comparison
  -- uses that same image as baseline and independently checks the BIR.
  let some p := select web structural selection bir digest statements (if web && !structural then file else []) |
    throw (IO.userError "ground selection or ABI")
  let proof ← evidence compact (bundle ++ (if compact then "/proof.okc" else "/proof.okp"))
  let q := {p with digest:=sha file}
  let a : Adequacy.Replay := ⟨q.subject,budget,statements,proof⟩
  demand (if web then Ground.Wasm.replay p q a file else Ground.X64.replay p q a file)
    "native subject, proof, translation or installation"
  IO.println s!"CHECKED native {if web then "Wasm32" else "x86-64"} {p.symbol} \
    {if structural then "structural" else "llvm"} {if rest.isEmpty then "fresh" else "cached"}"
  return 0

end OathKernel.Replay.CLI
