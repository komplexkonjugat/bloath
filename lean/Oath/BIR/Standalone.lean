import Oath.BIR.Validate
import Oath.BIR.Counter

/- File adapters for consumer-selected contracts, ordered comparisons
   and structured entry descriptors. Only the first two consume proofs.
   The caller supplies the requested use and every entry independently. -/
namespace Oath.BIR.Standalone
open Lean (Json)
open Generic

private def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def image (file : String) (limit := Validate.compactLimit) : IO (List Nat) := do
  return (← Frame.readFile file limit).data.toList.map UInt8.toNat

private def json (file : String) (depth := 3) : IO (Except String Json) := do
  let some text := String.fromUTF8? (← Frame.readFile file 16384) | return .error "expected UTF-8"
  return Validate.manifestJson text depth

private def report (result : Except String String) : IO UInt32 := do
  match result with
  | .error msg => IO.eprintln s!"REJECTED (BIR): {msg}"; return 1
  | .ok msg => IO.println s!"CHECKED BIR {msg}"; return 0

private def signature (wire : List Nat) (entry platform : String) : Except String Entry.Signature := do
  let some m := V31.decodeModule wire | throw "BIR decode"
  unless Validate.plainEntry m do throw "entry ownership"
  let some s := Entry.select m (octets entry) | throw "wrong linked entry"
  unless s.target == octets platform do throw "wrong platform"
  return s

def descriptor (args : List String) : IO UInt32 := do
  let [file,"--entry",entry,"--platform",platform,"--expect-oath",hash,"--witness",values] := args
    | return 2
  let some xs := (values.splitOn ",").mapM String.toNat? | return 2
  let wire ← image file V31.maxWireBytes
  report do
    let s ← signature wire entry platform
    unless Pin.entry ⟨octets entry,wire,s,xs⟩ hash wire do throw "descriptor, oath hash or admission witness"
    return s!"descriptor only {entry} {platform} oath hash {hash}"

-- A scalar contract is consumer input. Numeric literals are unsigned
-- JSON integers. Operators use prefix arrays, e.g. ["lt",0,["input",0]].
-- A clause is [value,defined]. In a postcondition input 0 is the result.
private def word : String → Except String Ty
  | "bool" => pure .bool
  | "u8" => pure .u8
  | "u16" => pure .u16
  | "u32" => pure .u32
  | "u64" => pure .u64
  | _ => throw "invalid contract type"

private def number : Nat → Json → Except String Scalar.Num
  | 0,_ => throw "expression depth"
  | n+1,j => do
    if let .ok x := j.getNat? then return .lit x
    let args := (← j.getArr?).toList
    match args with
    | [.str "input",i] => return .input (← i.getNat?)
    | [.str "half",x] => return .half (← number n x)
    | [.str "narrow",w,x] => return .narrow (← w.getNat?) (← number n x)
    | [.str op,x,y] =>
      let a ← number n x
      let b ← number n y
      match op with
      | "add" => return .add a b
      | "sub" => return .sub a b
      | "mul" => return .mul a b
      | "div" => return .div a b
      | "rem" => return .rem a b
      | "shr" => return .shr a b
      | _ => throw "numeric operator"
    | [.str op,w,x,y] =>
      let bits ← w.getNat?
      let a ← number n x
      let b ← number n y
      match op with
      | "shl" => return .shl bits a b
      | "and" | "or" => return .zip (op == "or") bits a b
      | _ => throw "word operator"
    | _ => throw "numeric expression"

private def predicate : Nat → Json → Except String Scalar.Pred
  | 0,_ => throw "predicate depth"
  | n+1,j => do
    if let .str "true" := j then return .lit true
    if let .str "false" := j then return .lit false
    match (← j.getArr?).toList with
    | [.str "not",a] => return .neg (← predicate n a)
    | [.str "both",a,b] => return .both (← predicate n a) (← predicate n b)
    | [.str "choose",a,b,c] => return .choose (← predicate n a) (← predicate n b) (← predicate n c)
    | [.str "fits",.str t,x] => return .fits (← word t) (← number n x)
    | [.str "eq",x,y] => return .eq (← number n x) (← number n y)
    | [.str "le",x,y] => return .le (← number n x) (← number n y)
    | [.str "lt",x,y] => return .lt (← number n x) (← number n y)
    | _ => throw "contract predicate"

private def clause (j : Json) : Except String Scalar.Clause := do
  let [v,d] := (← j.getArr?).toList | throw "expected [value,defined]"
  return ⟨← predicate 64 v,← predicate 64 d⟩

private def contractSpec (entry : String) (j : Json) : Except String Scalar.Contract := do
  unless (← j.getObj?).size == 6 do throw "contract fields"
  let params ← (← j.getObjValAs? (List String) "inputs").mapM word
  let result ← word (← j.getObjValAs? String "result")
  let witness ← j.getObjValAs? (List Nat) "witness"
  let wide ← j.getObjValAs? Nat "wide"
  unless wide ≤ 1 && params.length ≤ 64 && witness.length == params.length do throw "contract signature"
  let pre ← clause (← j.getObjVal? "pre")
  let post ← match ← j.getObjVal? "post" with
    | .str "any" => pure Scalar.Promise.any
    | .str "mean" => pure .mean
    | .str "firstHit" => pure (.firstHit params.length none)
    | .arr #[.str "firstHit",c] => pure (.firstHit params.length (some (← clause c)))
    | c => pure (.predicate (← clause c))
  return ⟨octets entry,params,result,pre,post,witness,wide == 1⟩

def contract (args : List String) : IO UInt32 := do
  let ocs :: ocp :: bir :: spec :: "--entry" :: entry :: "--platform" :: platform :: rest := args
    | return 2
  let some fuel := (match rest with
    | [] => some 2000000
    | ["--fuel",n] => n.toNat?
    | _ => none) | return 2
  unless fuel ≤ 2000000 do return 2
  let s ← Frame.readFile ocs
  let p ← Frame.readFile ocp
  let wire ← image bir
  let chosen ← json spec 64
  report do
    let c ← contractSpec entry (← chosen)
    let sig ← signature wire entry platform
    unless sig.abi == .report do throw "contract ABI"
    let (m,proofs) ← (Frame.decode s p).mapError (ReplayCheck.frameError fuel)
    let _ ← (ReplayCheck.runModule fuel m proofs).mapError ReplayCheck.Diagnostic.render
    let request : Selection := {purpose := .contract,arguments := .words c.params c.result c.witness}
    unless (Specification.contract c).bind request "" "" {wire,budget := 256} [] m do
      throw "contract or original roots"
    return s!"contract {entry} {platform}"

private def comparison (kind : Purpose) (a b : Validate.Bound) : Except String Specification := do
  match kind,a.specification,b.specification with
  | .equiv,.mathematical l,.mathematical r =>
    unless l.domain == r.domain && l.function == r.function do throw "different public definitions"
    return .equiv ⟨l,r.name,r.witness⟩
  | .swap,.immutable c l,.immutable d r =>
    unless c.params == d.params && c.result == d.result && c.domain == d.domain &&
        c.limit == d.limit && c.condition == d.condition && c.reference == d.reference do
      throw "different public view roles"
    return .swap c l r
  | _,_,_ => throw "wrong comparison constructor"

def pair (kind : Purpose) (args : List String) : IO UInt32 := do
  let ogs :: ogp :: left :: right :: lm :: rm :: "--expect-oath" :: hash :: "--left-entry" :: l ::
      "--right-entry" :: r :: "--platform" :: platform :: "--spec-module" :: idx :: tail := args
    | return 2
  let some i := idx.toNat? | return 2
  let (ll,rest) := match tail with
    | "--left-leaf" :: name :: more => (some name,more)
    | _ => (none,tail)
  let (rl,rest) := match rest with
    | "--right-leaf" :: name :: more => (some name,more)
    | _ => (none,rest)
  unless rest.isEmpty do return 2
  let (s,p) ← Frame.graphFiles ogs ogp
  let x ← image left
  let y ← image right
  let a ← json lm
  let b ← json rm
  report do
    let g ← (Frame.decodeGraph s p).mapError (ReplayCheck.frameError Graph.maxFuel)
    let _ ← Validate.checkedGraph g
    let _ ← signature x l platform
    let _ ← signature y r platform
    let first ← Validate.select ⟨hash,platform,l,ll,i⟩ (← a) g
    let second ← Validate.select ⟨hash,platform,r,rl,i⟩ (← b) g
    let spec ← comparison kind first second
    let request : Selection := ⟨kind,second.request.arguments,some first.request.arguments,none⟩
    let budget := if Recursion.libraries g then 128 else 256
    unless Pin.verify spec request hash {wire := y,other := x,budget} g do
      throw "ordered images, oath hash, admission witnesses or roots"
    return s!"{if kind == .swap then "swap" else "equiv"} {l} {r} {platform} oath hash {hash}"

private def policy (args : List String) : IO (Option OCV.Policy) := do
  match args with
  | ["--contract"] => return some .contract
  | ["--total"] => return some (.total none)
  | ["--total","--leaf",name] => return some (.total (some name))
  | "--oath" :: file :: "--expect-oath" :: hash :: "--spec-module" :: idx :: rest =>
    let some i := idx.toNat? | return none
    let leaf ← match rest with
      | [] => pure none
      | ["--leaf",name] => pure (some name)
      | _ => return none
    let .ok j ← json file | return none
    return some (.manifest hash j i leaf)
  | ["--reference",file,"--reference-entry",name,"--reference-binding",left,
     "--expect-oath",hash,"--domain",bounds,"--witness",v] =>
    let [a,b] := bounds.splitOn ":" | return none
    let (some lo,some hi,some w) := (a.toNat?,b.toNat?,v.toNat?) | return none
    unless lo ≤ w && w ≤ hi && hi < 2^64 do return none
    return some (.reference hash name left (← image file) ⟨lo,hi⟩ w)
  | _ => return none

private def pointArgs (text : String) (s : Entry.Signature) : Except String Immutable.Inputs := do
  unless text.utf8ByteSize ≤ 16384 do throw "point size"
  let args := (← (← Validate.manifestJson text).getArr?).toList
  unless args.length == s.inputs.length do throw "point arity"
  (args.zip s.inputs).mapM fun (j,t) => do
    if s.abi == .report then return .u64 (← j.getNat?)
    match t.shape,t.atom with
    | .value,.number ⟨32,false⟩ => return .u32 (← j.getNat?)
    | .value,.number ⟨64,false⟩ => return .u64 (← j.getNat?)
    | .slice,.number ⟨32,false⟩ => return .view none (← (← j.getArr?).toList.mapM Json.getNat?)
    | .array n,.number ⟨32,false⟩ => return .view (some n) (← (← j.getArr?).toList.mapM Json.getNat?)
    | _,_ => throw "point type"

def counter (args : List String) : IO UInt32 := do
  let ocv :: bir :: "--entry" :: entry :: "--platform" :: platform :: "--binding" :: binding ::
      "--point" :: point :: rest := args | return 2
  let some chosen ← policy rest | return 2
  let b ← Frame.readFile ocv Frame.maxGraphBytes
  let wire ← image bir
  report do
    let xs ← pointArgs point (← signature wire entry platform)
    let x ← OCV.verifyDetailed ⟨entry,platform,binding,xs,chosen,100000⟩ wire b
    let detail := match x.observed with
      | .normal n => s!"expected {x.expected.getD 0} observed {n}"
      | .trap k site clause => s!"trap {k} site {repr site} clause {repr clause}"
    return s!"counterexample {entry} {platform} point {point} {detail}"

end Oath.BIR.Standalone
