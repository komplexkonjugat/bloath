import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Checks.AxiomAudit
import Checks.Views
import Checks.WordCases
import Checks.Multisite
import Checks.Scalars
import Checks.Arrays
import Checks.Storage
import Checks.Aggregates
import Checks.CallStack
import Checks.Floats
import Checks.Simd
import Checks.Certificates
import Checks.LoopCertificates
import Checks.CallCertificates
import Checks.SafetyPlans
import Checks.ReleaseCases
import Checks.X64Elf
import Checks.X64Decode
import Checks.X64Machine
import Checks.X64Vector
import Checks.X64ABI
import Checks.X64Structural
import Checks.X64Storage
import Checks.X64Heap
import Checks.X64Numeric
import Checks.X64Shared
import Checks.X64LLVM
import Checks.X64Loops
import Checks.X64Calls
import Checks.X64Fallback
import Checks.X64Replay
import Oath.BIR.CheckedRoots
import Oath.BIR.Support
import Oath.BIR.Release
import Oath.BIR.Generic.ImmutableRefusal
import Oath.BIR.Generic.Observation
import Oath.Ground
import Checks.Wasm
import Checks.WasmExecution
import Checks.WasmStructural
import Checks.WasmLinear
import Checks.WasmHeap
import Checks.WasmFloat
import Checks.WasmWrappers
import Checks.WasmComplete
import Checks.WasmLLVM
import Checks.WasmLLVMLoops
import Checks.WasmLLVMOptimized
import Checks.WasmFallback
import Checks.WasmReplay
import Oath.Source
import OathKernel.Replay.Counter

/- Each refusal is universal in the candidate proof. The small closed
   reductions fix the counterexample in the decoded BIR machine. The
   compiled differential suite checks the deliberately faulty proof
   tables separately, including their raw acceptance in both checkers. -/
open Oath Oath.BIR Checks
set_option maxRecDepth 200000
set_option maxHeartbeats 150000000
set_option Elab.async false

elab "fixture% " name:str : term => do
  return Lean.toExpr (← faultBytes name.getString)

namespace Refusal

section
open Oath.Source
set_option backward.match.sparseCases false

theorem source_grouping :
    parseExpr (bytes "lo + (hi - lo) / 2") ≠ parseExpr (bytes "(lo + hi) / 2") ∧
    parseExpr (bytes "lo + (hi - lo) >> 1") ≠ parseExpr (bytes "lo + ((hi - lo) >> 1)") := by
  rw [Source.midpoint, Source.naive, Source.shift, Source.grouped_shift]
  constructor <;> intro h <;> have op := (Source.Expr.binary.inj (Option.some.inj h)).1
  · exact (by decide +kernel : bytes "+" ≠ bytes "/") op
  · exact (by decide +kernel : bytes ">>" ≠ bytes "+") op

private def clauses : Option Source.File → Option (List Bool)
  | some (.module [.decl ⟨_,_,_,.function f⟩]) =>
    some (f.contracts.map fun c => match c with | .requires _ => false | .ensures .. => true)
  | _ => none

-- Both files must parse. The single missing postcondition changes the
-- function's clause list even though the same function body remains.
theorem source_contract :
    clauses (Source.parse (bytes "fn f() requires p ensures { r => q } { x }")) = some [false,true] ∧
    clauses (Source.parse (bytes "fn f() requires p { x }")) = some [false] := by decide +kernel

theorem source_token :
    (Source.parse (bytes "fn f(){ # }")).isNone = true ∧
    (Source.parse (bytes "fn f(){ 0b102 }")).isNone = true ∧
    (Source.lex [47,47,0xed,0xa0,0x80]).isNone = true := by decide +kernel

theorem source_escape :
    (Source.parse (bytes "fn f(){ \"\\q\" }")).isNone = true ∧
    (Source.parse (bytes "fn f(){ '\\u{D800}' }")).isNone = true := by decide +kernel

theorem source_unclosed :
    (Source.parse (bytes "fn f(){ if b { x }")).isNone = true ∧
    (Source.parse (bytes "fn f(){ x[1) }")).isNone = true := by decide +kernel

theorem source_trailing :
    (Source.parse (bytes "fn f(){} extra")).isNone = true ∧
    (Source.parse (bytes "Package {} extra")).isNone = true ∧
    (parseExpr (bytes "x y")).isNone = true := by decide +kernel

theorem source_syntax :
    (Source.parse (bytes "/*x*/fn f(){}")).isNone = true ∧
    (Source.parse (bytes "fn f(){let mut x = 1}")).isNone = true ∧
    (Source.parse (bytes "fn f(){x as u64}")).isNone = true ∧
    (Source.parse (bytes "import foo")).isNone = true := by decide +kernel

theorem source_prefix :
    (parseExpr (bytes "fail(MyErr { code: 7u64 })")).isNone = true ∧
    (parseExpr (bytes "fail .Err(1)")).isNone = true ∧
    (parseExpr (bytes "try(ok_fn())")).isNone = true ∧
    (parseExpr (bytes "try -1")).isNone = true ∧
    (parseExpr (bytes "try[0]")).isNone = true := by decide +kernel

theorem source_defer :
    (Source.parse (bytes "fn f(){ defer(v = 2u64) }")).isNone = true ∧
    (Source.parse (bytes "fn f(){ errdefer(out = 77u64) }")).isNone = true ∧
    (Source.parse (bytes "fn f(){ defer -1 }")).isNone = true := by decide +kernel

theorem source_statement :
    (Source.parse (bytes "fn f() -> i64 { let x = 1i64\n -2i64\n x }")).isNone = true ∧
    (Source.parse (bytes "fn f(){ _ = x }")).isNone = true ∧
    (parseExpr (bytes "[return]") matches some (.array [.ret none])) = true ∧
    (parseExpr (bytes "[break]") matches some (.array [.exit none])) = true := by decide +kernel

theorem source_default :
    (Source.parse (bytes "fn f(@unused x: u8 = 1u8) {}")).isNone = true := by decide +kernel

theorem source_heads :
    (parseExpr (bytes "{ scope(max_concurrency = 4)\n{ 42 } }")).isNone = true ∧
    (parseExpr (bytes "{ with_timeout(std.time.seconds(1))\n{ 42u64 } }")).isNone = true ∧
    (parseExpr (bytes "scope(42)")).isNone = true ∧
    (parseExpr (bytes "with_timeout(42)")).isNone = true ∧
    (parseExpr (bytes "{ let v = assert? }")).isNone = true := by decide +kernel

theorem source_braces :
    (parseExpr (bytes "{ while x is .A { a: 1 } is true\n{ 42 } }")).isNone = true ∧
    (parseExpr (bytes "{ if x is .A { a\n a }\n{ 42 } }")).isNone = true ∧
    (parseExpr (bytes "if { x } is 1 && Pair { a: 1 } == p { true } else { false }")).isNone =
      true := by decide +kernel

theorem source_self_pattern :
    (Source.parse (bytes "fn f() { match x { .Self A => 1 } }")).isNone = true := by decide +kernel

private def selection (src : String) : Source.Selection :=
  ⟨.linux64,⟨[],[bytes "f"]⟩,[],[("x.blood",bytes src)]⟩

private def refused (src : String) : Bool :=
  (Source.parse (bytes src)).isSome && (Source.resolve (selection src)).isNone

theorem source_binding :
    (Source.resolve (selection "fn f(x:u8)->u8{let x=x;x}")).isSome = true ∧
    refused "fn f(x:u8)->u8{let x=false;x}" = true ∧
    refused "fn f()->u8{let y=x;y}" = true := by decide +kernel

theorem source_width :
    refused "fn f(x:u8)->i8{x}" = true ∧ refused "fn f(x:i8)->i16{x}" = true ∧
    refused "fn f(x:f32)->f64{x}" = true ∧ refused "fn f(x:u8)->u8{x+1i8}" = true := by
  decide +kernel

theorem source_predicate :
    refused "fn f(x:u8) requires x {}" = true ∧
    refused "fn f(x:u8){assert x}" = true ∧
    refused "fn f(x:u8)->u8 ensures {r=>r==false}{x}" = true := by decide +kernel

theorem source_ownership :
    refused "fn f(move x:u8)->u8{let y=move x;x}" = true ∧
    refused "fn f(x:u8){x=1}" = true ∧ refused "fn f(xs:[u8]){xs[0]=1}" = true ∧
    refused "fn f(move v:Vec<u8>)->u64{let w=v;v.len()}" = true := by decide +kernel

-- The empty arm returns in the move case so the join alone cannot
-- reject the program. The borrowed payload needs the scrutinee alive.
theorem source_match_loan :
    refused "enum E{One(Vec<u8>),Empty}\nfn f(move e:E)->u64{match e{\
      .One(v)=>{drop_box(move e);v.len()},.Empty=>{return 0}}}\nfn drop_box(move e:E){}" = true ∧
    refused "enum E{One(Vec<u8>),Empty}\nfn f(move e:E)->u64{match e{\
      .One(v)=>{clear(mut e);v.len()},.Empty=>0}}\nfn clear(mut e:E){}" = true := by decide +kernel

-- Both functions return a byte. The slice escapes the arm through
-- either the match result or a record written before the join.
theorem source_match_slice :
    let box := "enum E{One(Vec<u8>),Empty}\nfn drop_box(move e:E){}\n"
    (Source.resolve (selection "fn f(xs:view [u8])->u8{let s=xs[0..1];s[0]}")).isSome = true ∧
    refused (box ++ "fn f(move e:E,xs:[u8])->u8{let s=match e{.One(v)=>v[0..1],.Empty=>xs[0..1]};\
      drop_box(move e);s[0]}") = true ∧
    refused (box ++ "struct Hold{s:[u8]}\nfn f(move e:E,xs:[u8])->u8{let h=Hold{s:xs[0..1]};\
      match e{.One(v)=>{h=Hold{s:v[0..1]}},.Empty=>{}};drop_box(move e);h.s[0]}") = true := by
  decide +kernel

theorem source_match_copy :
    let arm := "@derive(Copy)\nenum E{One(u8),Empty}\nfn f(move e:E)->u8{match e{.One(v)=>"
    (Source.resolve (selection (arm ++ "{let n=v;let x=move v;n+x},.Empty=>0}}"))).isSome = true ∧
    refused (arm ++ "{v=9;v},.Empty=>0}}") = true ∧
    refused (arm ++ "{inc(mut v);v},.Empty=>0}}\nfn inc(mut a:u8){a+=1}") = true := by
  decide +kernel

theorem source_match_fields :
    let pair := "enum E{One((u8,u8)),Empty}\n"
    let record := "@derive(Copy)\nstruct S{a:u8}\nenum E{One(S),Empty}\n"
    let arm := "fn f(e:E)->u8{match e{.One(v)=>"
    let inc := "\nfn inc(mut a:u8){a+=1}"
    refused (pair ++ arm ++ "{v.0=9;v.0},.Empty=>0}}") = true ∧
    refused (pair ++ arm ++ "{inc(mut v.0);v.0},.Empty=>0}}" ++ inc) = true ∧
    refused (record ++ arm ++ "{v.a=9;v.a},.Empty=>0}}") = true ∧
    refused (record ++ arm ++ "{inc(mut v.a);v.a},.Empty=>0}}" ++ inc) = true := by decide +kernel

theorem source_binary_loan :
    (Source.resolve (selection "fn f(move s:str)->bool{s==s}")).isSome = true ∧
    refused "fn f(move s:str)->bool{s==eat(move s)}\nfn eat(move s:str)->str{s}" = true := by
  decide +kernel

theorem source_match_payload :
    refused "enum I{X(u8),Y}\nenum O{Wrap(I),Empty}\n\
      fn f(o:O)->u8{match o{.Wrap(.X(n))=>n,.Empty=>0u8}}" = true ∧
    refused "enum I{X{n:u8},Y}\nenum O{Wrap(I),Empty}\n\
      fn f(o:O)->u8{match o{.Wrap(.X{n})=>n,.Empty=>0u8}}" = true := by decide +kernel

theorem source_let_payload :
    refused "enum E{A(u8),B}\nfn f(move p:(E,u8))->u8{let (.A(x),y)=p;x+y}" = true ∧
    refused "enum E{A(u8),B}\nstruct W{e:E}\nfn f(move w:W)->u8{let W{e:.A(x)}=w;x}" = true ∧
    refused "enum E{A{x:u8},B}\nfn f(move p:(E,u8))->u8{let (.A{x},y)=p;x+y}" = true := by
  decide +kernel

theorem source_mask :
    let mask : Source.Plan := {size := 4,align := 1,stride := some (4,1)}
    Source.layout .linux64 [] (.lanes 64 4 true) = some mask ∧
    Source.layout .wasm32 [] (.lanes 32 4 true) = some mask ∧
    validTypes .linux64 [⟨.mask 4,{size := 32,align := 16,stride := some (4,8)}⟩] = false ∧
    refused "fn f(a:simd<f32,4>,b:simd<f32,4>)->simd<bool,2>{a>b}" = true := by decide +kernel

theorem source_identity_cast :
    (Source.resolve (selection "fn f(x:u8,y:f32)->(u16,f64){(x.to_u16(),y.to_f64())}")).isSome = true ∧
    refused "fn f(x:u8)->u8{x.to_u8()}" = true ∧
    refused "fn f(x:f32)->f32{x.to_f32()}" = true := by decide +kernel

theorem source_reduce_add :
    refused "fn f(x:simd<f32,16>)->f32{x.reduce_add()}" = true ∧
    refused "fn f(x:simd<f64,8>)->f64{x.reduce_add()}" = true ∧
    refused "fn f(x:simd<f32,3>)->f32{x.reduce_add()}" = true := by decide +kernel

theorem source_simd_shape :
    (Source.resolve (selection "fn f(x:f32)->(f32,f32,f32){(std.simd.f32x2.splat(x).reduce_add(),\
      std.simd.f32x4.splat(x).reduce_add(),std.simd.f32x8.splat(x).reduce_add())}")).isSome = true ∧
    (Source.resolve (selection "fn f(x:f64)->(f64,f64){(std.simd.f64x2.splat(x).reduce_add(),\
      std.simd.f64x4.splat(x).reduce_add())}")).isSome = true ∧
    refused "fn f(x:f32)->simd<f32,16>{std.simd.f32x16.splat(x)}" = true ∧
    refused "fn f(x:f64)->simd<f64,8>{std.simd.f64x8.splat(x)}" = true := by decide +kernel

private def foreignField (field : String) : Source.Selection :=
  ⟨.linux64,⟨bytes "api",[bytes "f"]⟩,
   [("a/package.blood",bytes "Package{name:\"api\",deps:[Dep{name:\"dep\"}]}"),
    ("d/package.blood",bytes "Package{name:\"dep\"}")],
   [("a/use.blood",bytes ("fn f(s:vault.Secret)->u32{s." ++ field ++ "}")),
    ("d/secret.blood",bytes "namespace vault\npub struct Secret{priv val:u32,other:u32}")]⟩

theorem source_private_fields :
    (Source.resolve (foreignField "other")).isSome = true ∧
    (Source.resolve (foreignField "val")).isNone = true ∧
    (Source.resolve (selection "struct Secret{priv val:u32}\nfn f(mut s:Secret){s.val=7}")).isSome = true ∧
    (Source.resolve (selection "fn f(s:vault.Secret)->u32{s.val}\n\
      namespace vault\npub struct Secret{priv val:u32}")).isSome = true ∧
    refused "fn f(mut s:vault.Secret){s.val=7}\nnamespace vault\npub struct Secret{priv val:u32}" = true := by
  decide +kernel

theorem source_helpers :
    refused "fn f()->u8{g()}" = true ∧
    refused "fn f()->u8{g()}\nfn g()->u8{true}" = true ∧
    refused "fn f(x:u8)->u8{g<u16>(x)}\nfn g<T>(move x:T)->T{x}" = true := by decide +kernel

theorem source_cycles :
    refused "struct S{x:S}\nfn f(s:S){}" = true ∧
    refused "type A=B\ntype B=A\nfn f(x:A){}" = true ∧
    refused "const A:u8=A\nfn f()->u8{A}" = true := by decide +kernel

private def recordLayout (off : Nat) : Source.Types :=
  [⟨.int 8 false,{size := 1,align := 1}⟩,⟨.int 32 false,{size := 4,align := 4}⟩,
   ⟨.record ⟨[],[bytes "S"]⟩ [] [⟨bytes "a",0,false⟩,⟨bytes "b",1,false⟩] false,
    {size := 8,align := 4,fields := [⟨off,1,1⟩,⟨0,4,4⟩]}⟩]

-- Byte 5 is in bounds and aligned but not the canonical field offset.
theorem source_offsets :
    validTypes .linux64 (recordLayout 4) = true ∧ validTypes .linux64 (recordLayout 5) = false ∧
    (Source.layout .wasm32 (recordLayout 4) (.array 1 (2^29))).isNone = true ∧
    (Source.layout .linux64 [] (.array 0 1)).isNone = true := by decide +kernel

theorem source_drops :
    let ts : Source.Types := [⟨.text,{size := 24,align := 8,drop := true}⟩]
    let xs : Source.Locals := [⟨[97],0,0,true,true,true,false⟩,⟨[98],1,0,true,true,false,false⟩,
      ⟨[99],2,0,false,false,true,true⟩]
    checkDrops ts xs [0] = true ∧ checkDrops ts xs [] = false ∧
      checkDrops ts xs [0,1] = false ∧ checkDrops ts xs [0,2] = false ∧
      checkDrops ts xs [0,0] = false := by decide +kernel

theorem source_authority (s : Source.Selection) (a : Source.Candidate)
    (missing : Source.resolve s = none ∨ s ≠ a.subject ∨
      ∀ r, Source.resolve s = some r → r.program ≠ a.program) : confirms s a = false := by
  cases h : confirms s a with
  | false => rfl
  | true =>
    obtain ⟨eq,r,ok,matchProgram⟩ := confirmed h
    rcases missing with absent | wrong | changed
    · rw [absent] at ok; contradiction
    · exact False.elim (wrong eq)
    · exact False.elim (changed r ok matchProgram)

end

section
open Oath.Source.Scalar
open Oath.BIR.Generic (Action Code Integer)
set_option backward.match.sparseCases false

private def scalarBlock (id : Nat) (xs : List Action) : Code :=
  xs.zipIdx.map fun (a,i) => (⟨0,id,i⟩,{action := a})

private def byteTy : Integer := ⟨8,false⟩
private def byteArg : TypeOf := .number byteTy
private def checkedAdd : Action := .guard (.arithmetic 3 byteTy .add 0 2) .checked
private def checkedDiv : Action := .guard (.arithmetic 4 byteTy .div 0 1) .checked

private def orderedBody : Source.Scalar.Function :=
  let x := Expression.localAt 0
  let add := Op.checked byteTy .add
  ⟨[⟨byteArg,false⟩,⟨byteArg,false⟩],byteArg,[],
   .binary add (.binary add x (.literal byteArg 1))
     (.binary (.checked byteTy .div) x (.localAt 1)),[]⟩

private def scalarPair (a b : Action) (n := 1) : Bool :=
  let p := scalarBlock 0 [.copy (.reg 0) (.slot 0) false,.copy (.reg 1) (.slot 1) false,
    .literal 2 n,a,b,.guard (.arithmetic 5 byteTy .add 3 4) .checked,.ret 5]
  validates p ⟨0,List.replicate 6 byteArg,[byteArg,byteArg],byteArg⟩ orderedBody

theorem source_scalar_order :
    scalarPair checkedAdd checkedDiv = true ∧ scalarPair checkedDiv checkedAdd = false ∧
    orderedBody.eval .contract (fun i => if i = 0 then 255 else 0) = some (.trap 0) ∧
    orderedBody.eval .contract (fun _ => 0) = some (.trap 1) := by decide +kernel

theorem source_scalar_operator :
    scalarPair (.guard (.arithmetic 3 ⟨8,true⟩ .add 0 2) .checked) checkedDiv = false ∧
    scalarPair (.guard (.arithmetic 3 byteTy .add 0 2) .proved) checkedDiv = false ∧
    scalarPair (.binary 3 byteTy 5 0 2) checkedDiv = false ∧
    scalarPair checkedAdd checkedDiv 2 = false := by decide +kernel

private def scalarCast (t u : Integer) : Bool :=
  let f : Source.Scalar.Function := ⟨[⟨byteArg,false⟩],.number ⟨16,false⟩,[],
    .unary (.cast byteTy ⟨16,false⟩) (.localAt 0),[]⟩
  let p := scalarBlock 0 [.copy (.reg 0) (.slot 0) false,.cast 1 t u 0,.ret 1]
  validates p ⟨0,[byteArg,f.result],[byteArg],f.result⟩ f

theorem source_scalar_cast :
    scalarCast byteTy ⟨16,false⟩ = true ∧ scalarCast byteTy ⟨32,false⟩ = false ∧
    scalarCast ⟨8,true⟩ ⟨16,false⟩ = false := by decide +kernel

private def guardedBody : Source.Scalar.Function :=
  let z := Expression.literal byteArg 0
  let div := Expression.binary (.checked byteTy .div) z z
  ⟨[⟨.boolean,false⟩],.boolean,[],
    .lazyBool false (.localAt 0) (.binary (.binary byteTy .eq) div z),[]⟩

private def scalarLazy (gate : Action) : Bool :=
  let p := scalarBlock 0 [.copy (.reg 0) (.slot 0) false,gate] ++
    scalarBlock 1 [.literal 1 0,.guard (.arithmetic 2 byteTy .div 1 1) .checked,
      .binary 3 byteTy 21 2 1,.branch 3 3 2] ++
    scalarBlock 2 [.literal 4 0,.ret 4] ++ scalarBlock 3 [.literal 5 1,.ret 5]
  validates p ⟨0,[.boolean,byteArg,byteArg,.boolean,.boolean,.boolean],[.boolean],.boolean⟩ guardedBody

theorem source_scalar_lazy :
    scalarLazy (.branch 0 1 2) = true ∧ scalarLazy (.jump 1) = false ∧
    scalarLazy (.branch 0 2 1) = false ∧
    guardedBody.eval .frozen (fun _ => 0) = some (.returned 0) ∧
    guardedBody.eval .frozen (fun _ => 1) = some (.trap 1) := by decide +kernel

private def clauseBody (k : Nat) : Source.Scalar.Function :=
  let c := Expression.localAt 0
  ⟨[⟨.boolean,false⟩],.unit,if k = 4 then [c] else [],
    if k = 8 then .check 8 c else .literal .unit 0,if k = 5 then [(none,c)] else []⟩

private def scalarClause (k trap : Nat) (gate : Action := .branch 0 1 2) : Bool :=
  let p := scalarBlock 0 [.copy (.reg 0) (.slot 0) false,gate] ++
    scalarBlock 1 [.literal 1 0,.ret 1] ++ scalarBlock 2 [.trap trap]
  validates p ⟨0,[.boolean,.unit],[.boolean],.unit⟩ (clauseBody k)

theorem source_scalar_contracts :
    scalarClause 4 4 = true ∧ scalarClause 5 5 = true ∧ scalarClause 8 8 = true ∧
    scalarClause 4 4 (.jump 1) = false ∧ scalarClause 5 5 (.jump 1) = false ∧
    scalarClause 8 8 (.jump 1) = false ∧ scalarClause 4 5 = false ∧ scalarClause 8 5 = false ∧
    scalarClause 5 8 = false ∧ scalarClause 8 3 = false ∧ scalarClause 8 6 = false ∧
    scalarClause 8 7 = false := by decide +kernel

theorem source_scalar_wire :
    Source.Scalar.check ⟨.linux64,⟨[],[Source.bytes "scalar",Source.bytes "check"]⟩,[],
      [("x.blood",Source.bytes "namespace scalar\npub fn check(x:bool){assert !x}")]⟩
      (fixture% "source/check") = true := by decide +kernel

end

section
open Oath.Source.Control
open Oath.Source.Scalar (Value Parameter)
open Oath.BIR.Generic (Action Code)
set_option backward.match.sparseCases false

private def controlBlock (fn block : Nat) (xs : List Action) : Code :=
  xs.zipIdx.map fun (a,i) => (⟨fn,block,i⟩,{action := a,origin := some i})

private def rootFn : Source.Symbol := ⟨[],[[102]]⟩
private def otherFn : Source.Symbol := ⟨[],[[103]]⟩
private def ctrlParams : List Parameter := [⟨byteArg,false⟩,⟨byteArg,false⟩]
private def argAt (i : Nat) := Value.arg byteArg i
private def actual (i j : Nat) : Generic.Binding := ⟨.slot i,[],j,.leaf (.word 8)⟩

-- A genuine two-frame call. The continuation must add the saved
-- first argument to the result of the helper, in the caller's frame.
private def controlCall (target : Nat) (args : List Generic.Binding)
    (afterCall : Action := .copy (.reg 1) (.slot 0) false) : Bool :=
  let call := Flow.call 0 otherFn [argAt 0,argAt 1] byteArg fun _ =>
    let op := Source.Scalar.Op.checked byteTy .add
    let result := argAt (resultCell 2 0)
    .perform 2 op result (argAt 0) fun _ => .ret (.app op result (argAt 0))
  let p := controlBlock 0 0 [.direct 0 8 target args [],afterCall,
    .guard (.arithmetic 2 byteTy .add 0 1) .checked,.ret 2] ++
    controlBlock 1 0 [.copy (.reg 0) (.slot 1) false,.ret 0]
  let layout := fun id => FrameInfo.mk ⟨id,List.replicate 3 byteArg,[byteArg,byteArg],byteArg⟩ []
  validates ⟨p,[(rootFn,⟨ctrlParams,byteArg,call,0⟩),(otherFn,⟨ctrlParams,byteArg,.ret (argAt 1),0⟩)],
    [(rootFn,layout 0),(otherFn,layout 1)]⟩

theorem source_control_arguments :
    controlCall 1 [actual 0 0,actual 1 1] = true ∧
    controlCall 1 [actual 0 0] = false ∧
    controlCall 1 [actual 1 0,actual 0 1] = false ∧
    controlCall 1 [actual 0 1,actual 1 0] = false := by decide +kernel

theorem source_control_continuation :
    controlCall 0 [actual 0 0,actual 1 1] = false ∧
    controlCall 1 [actual 0 0,actual 1 1] (.ret 0) = false ∧
    controlCall 1 [actual 0 0,actual 1 1] (.copy (.reg 1) (.slot 1) false) = false := by decide +kernel

private def controlPost (first second : Action) : Bool :=
  let cond := Oath.Source.Control.read (.named 1)
  let clause := checkClause 0 5 cond
  let f := function [⟨.boolean,false⟩] .boolean [] (returning (Oath.Source.Control.read (.named 0)))
    [(some 1,clause),(some 1,clause)]
  let p := controlBlock 0 0 [.copy (.reg 0) (.slot 0) false,first] ++
    controlBlock 0 1 [second] ++ controlBlock 0 2 [.ret 0] ++ controlBlock 0 3 [.trap 5]
  validates ⟨p,[(rootFn,f)],[(rootFn,⟨⟨0,[.boolean],[.boolean],.boolean⟩,[]⟩)]⟩

theorem source_control_ensures :
    controlPost (.branch 0 1 3) (.branch 0 2 3) = true ∧
    controlPost (.ret 0) (.branch 0 2 3) = false ∧
    controlPost (.branch 0 1 3) (.ret 0) = false := by decide +kernel

-- The inner condition can continue the inner loop or resume the
-- enclosing one. The outer false edge alone reaches the return.
private def controlLoops (outer inner back leave : Nat) : Bool :=
  let test := Oath.Source.Control.read (.named 0)
  let next := Oath.Source.Control.read (.named 1)
  let body := whileLoop 2 1 test (whileLoop 2 2 next (constant unit))
  let f := function [⟨.boolean,false⟩,⟨.boolean,false⟩] .boolean [] (Oath.Source.Control.seq body test) []
  let p := controlBlock 0 0 [.jump 1] ++
    controlBlock 0 1 [.copy (.reg 0) (.slot 0) false,.branch 0 2 leave] ++
    controlBlock 0 2 [.jump 3] ++
    controlBlock 0 3 [.copy (.reg 1) (.slot 1) false,.branch 1 4 inner] ++
    controlBlock 0 4 [.jump back] ++ controlBlock 0 5 [.jump outer] ++ controlBlock 0 6 [.ret 0]
  let l := FrameInfo.mk ⟨0,[.boolean,.boolean],[.boolean,.boolean],.boolean⟩ [(0,0),(1,1)]
  validates ⟨p,[(rootFn,f)],[(rootFn,l)]⟩

theorem source_control_targets :
    controlLoops 1 5 3 6 = true ∧ controlLoops 1 6 3 6 = false ∧
    controlLoops 1 5 1 6 = false ∧ controlLoops 3 5 3 6 = false := by decide +kernel

theorem source_control_back_edge :
    controlLoops 1 5 4 6 = false ∧ controlLoops 1 5 3 2 = false ∧
    controlLoops 6 5 3 6 = false := by decide +kernel

theorem source_control_wire :
    Source.Control.check ⟨.linux64,⟨[],[Source.bytes "control",Source.bytes "spin"]⟩,[],
      [("x.blood",Source.bytes "namespace control\npub fn spin(x:u8)->u8 { while x > 0 { continue }\n1 / x }")]⟩
      (fixture% "source/spin") = true := by decide +kernel

local elab "controlText% " name:str : term => do
  return Lean.mkStrLit (← IO.FS.readFile s!"Checks/source/{name.getString}.blood")

private def conditionSource : Source.Selection :=
  ⟨.linux64,⟨[],[Source.bytes "control",Source.bytes "innerCondition"]⟩,[],
   [("input.blood",Source.bytes (controlText% "conditions"))]⟩

private def conditionWire : List Nat := fixture% "source/innerCondition"

-- In the v33 link, 8.2 breaks to block 18 and 12.10 continues to block 5.
-- Change just the destination byte to the outer exit (2) or header (1).
theorem source_control_condition :
    Source.Control.check conditionSource conditionWire = true ∧
    Source.Control.check conditionSource (conditionWire.set 1197 2) = false ∧
    Source.Control.check conditionSource (conditionWire.set 1408 1) = false := by decide +kernel

private def joinSource : Source.Selection :=
  ⟨.linux64,⟨[],[Source.bytes "control",Source.bytes "forWhile"]⟩,[],
   [("input.blood",Source.bytes (controlText% "loopJoins"))]⟩

private def joinWire : List Nat := fixture% "source/forWhile"

-- Skip the inner initialization, force the second && operand's false
-- edge into the body, or redirect the inner back-edge to the outer latch.
theorem source_control_joins :
    Source.Control.check joinSource joinWire = true ∧
    Source.Control.check joinSource (joinWire.set 1091 6) = false ∧
    Source.Control.check joinSource (joinWire.set 1299 10) = false ∧
    Source.Control.check joinSource (joinWire.set 1425 4) = false := by decide +kernel

end

section
open Oath.Source.Numeric
open Oath.BIR.Generic (Action Code FP)
set_option backward.match.sparseCases false

private def laneSource : Source.Selection :=
  ⟨.linux64,⟨[],[Source.bytes "numbers",Source.bytes "lanes"]⟩,[],[("input.blood",Source.bytes
    "namespace numbers
     pub fn lanes(a:f32,b:f32,c:f32,d:f32,k:f32)->f32{
       let xs = std.simd.f32x4.from_array([a,b,c,d])
       let ys = xs * std.simd.f32x4.splat(k)
       let mask = ys > xs
       std.simd.f32x4.select(mask,ys,xs).reduce_add()
     }")]⟩

private def laneWire : List Nat := fixture% "source/numeric/lanes"

theorem source_numeric_wire : Source.Numeric.check laneSource laneWire = true := by decide +kernel

-- Change just the comparison, the vector operation, or the two select arms.
theorem source_numeric_mask :
    Source.Numeric.check laneSource (laneWire.set 0x291 23) = false ∧
    Source.Numeric.check laneSource (laneWire.set 0x261 16) = false ∧
    Source.Numeric.check laneSource ((laneWire.set 0x2d3 15).set 0x2d4 14) = false := by decide +kernel

-- Change [r0,r1,r2,r3] before the array-to-vector copy, or reduce
-- another live vector in place of the selected one.
theorem source_numeric_order :
    Source.Numeric.check laneSource ((laneWire.set 0x21b 1).set 0x21c 0) = false ∧
    Source.Numeric.check laneSource (laneWire.set 0x2e2 15) = false := by decide +kernel

private def numericBlock (xs : List Action) : Code :=
  xs.zipIdx.map fun (a,i) => (⟨0,0,i⟩,{action := a,origin := some i})

private def numericShift (k : Generic.Arithmetic) (n : Nat) (signed : Bool) : Bool :=
  let t : Generic.Integer := ⟨64,signed⟩
  let u := Source.Numeric.Ty.word (.number t)
  let f : Source.Numeric.Function := ⟨[⟨u,false⟩],u,
    .int 2 (.checked t k) (.arg u 0) (.lit u n) fun _ => .ret (.result u 2)⟩
  let p := numericBlock [.copy (.reg 0) (.slot 0) false,.literal 1 n,
    .guard (.arithmetic 2 t k 0 1) .proved,.ret 2]
  validates p ⟨0,[u,u,u],[u],u⟩ f

theorem source_numeric_shift :
    numericShift .shr 63 false = true ∧ numericShift .shl 63 false = true ∧
    numericShift .shr 64 false = false ∧ numericShift .shl 65 false = false ∧
    numericShift .shr 1 true = false ∧ numericShift .add 1 false = false ∧
    Source.Numeric.shift (.checked ⟨64,false⟩ .shr) (.lit (.word (.number ⟨32,false⟩)) 1) = false ∧
    Source.Numeric.shift (.checked ⟨64,false⟩ .shr) (.result (.word (.number ⟨64,false⟩)) 1) = false :=
  by decide +kernel

private def numericCast (bits : Nat) (sign : Bool) : Bool :=
  let t := Source.Numeric.Ty.float .f64
  let u := Source.Numeric.Ty.word (.number ⟨32,false⟩)
  let f : Source.Numeric.Function := ⟨[⟨t,false⟩],u,
    .real 1 (.toInt .f64 ⟨32,false⟩) (.arg t 0) (.arg t 0) fun _ => .ret (.result u 1)⟩
  let p := numericBlock [.fp (.reg 0) (.move .f64 (.slot 0) false),
    .fp (.reg 1) (.toInt .f64 ⟨bits,sign⟩ 0),.ret 1]
  validates p ⟨0,[t,u],[t],u⟩ f

theorem source_numeric_cast :
    numericCast 32 false = true ∧ numericCast 32 true = false ∧
    numericCast 16 false = false := by decide +kernel

private def neutral (tag rhs : Nat) (erase : Bool) : Bool :=
  let t := Source.Numeric.Ty.float .f32
  let f : Source.Numeric.Function := ⟨[⟨t,false⟩],t,
    .real 2 (.binary .f32 tag) (.arg t 0) (.lit t rhs) fun _ => .ret (.result t 2)⟩
  let op := if erase then Generic.FP.Op.move .f32 (.reg 0) false else .binary .f32 tag 0 1
  let p := numericBlock [.fp (.reg 0) (.move .f32 (.slot 0) false),.literal 1 rhs,
    .fp (.reg 2) op,.ret 2]
  validates p ⟨0,[t,t,t],[t],t⟩ f

theorem source_numeric_neutral :
    [(18,0x3f800000),(16,0x80000000),(17,0),(19,0x3f800000)].all
      (fun (op,y) => neutral op y false && !neutral op y true) = true := by decide +kernel

-- The arithmetic result can carry either sign and a new payload. A
-- subsequent bitcast must observe that exact choice.
theorem source_numeric_payload (m : Mode) (q : Generic.Quiet .f32 u) :
    let t := Source.Numeric.Ty.float .f32
    let v := Source.Numeric.Value.result t 0
    let tr := Tree.real 0 (.binary .f32 18) (.lit t 0x7f800001) (.lit t 0x3f800000) fun _ =>
      .real 1 (.bits .f32 true) v v fun _ => .ret (.result (.word (.number ⟨32,false⟩)) 1)
    tr.Runs m {inputs := fun _ _ => 0} (.returned (.word u)) ∧ u ≠ 0x7f800001 := by
  constructor
  · exact ⟨u,Generic.Produced.quiet.mpr q,u,rfl,rfl⟩
  · rintro rfl
    exact no_elision (f := .f32) (k := 18) (x := 0x7f800001) (y := 0x3f800000) (by decide)
      (Generic.Produced.quiet.mpr q) (by constructor <;> decide)

end

section
open Oath.Source.Aggregate
open Oath.BIR.Generic (Action)
set_option backward.match.sparseCases false

private def memoryBlock (rows : List Action) (t : Flow) : Bool :=
  validates ⟨controlBlock 0 0 rows,fun _ j => some j⟩ 0 3 t

private def projectField (decl j : Nat) : Bool :=
  let op := Op.project [(.record 5,1)]
  let vs := [Value.input 0]
  memoryBlock [.extract 0 (.slot 0) [(.record decl,j)],.ret 0]
    (.perform 0 op vs (fun _ => .ret (apply op vs)) (some 0))

theorem source_aggregate_fields :
    projectField 5 1 = true ∧ projectField 5 0 = false ∧ projectField 6 1 = false := by decide +kernel

private def makeTag (id tag : Nat) : Bool :=
  let op := Op.pack (.variant 4 2)
  let vs := [Value.input 0]
  memoryBlock [.copy (.reg 0) (.slot 0) false,.make 1 (.variant id tag) [0],.ret 1]
    (.perform 1 op vs (fun _ => .ret (apply op vs)))

theorem source_aggregate_tag :
    makeTag 4 2 = true ∧ makeTag 4 1 = false ∧ makeTag 5 2 = false := by decide +kernel

private def memoryWrite (slot index : Nat) (mode : Bounds) : Bool :=
  let shape : Generic.Shape := ⟨8,.owned 8⟩
  let op := Op.write (.array shape)
  let vs := [Value.input 0,.word 7,.word 17]
  memoryBlock [.literal 0 7,.literal 1 17,.guard (.store slot index 1 shape) mode,.ret 1]
    (.perform 2 op vs (fun _ => .ret (.word 17)) (some 0))

theorem source_aggregate_address :
    memoryWrite 0 0 .checked = true ∧ memoryWrite 0 0 .proved = true ∧
    memoryWrite 1 0 .checked = false ∧ memoryWrite 0 1 .checked = false := by decide +kernel

private def sliceGuard (mode : Bounds) (swap : Bool) : Bool :=
  let shape : Generic.Shape := ⟨8,.slice none⟩
  let load := Action.guard (.load 2 0 0 shape) mode
  let quotient := Action.guard (.arithmetic 3 ⟨8,false⟩ .div 1 1) .checked
  let op := Op.read (.array shape)
  let div := Op.calc (.checked ⟨8,false⟩ .div)
  let vs := [Value.input 2,.input 2]
  let a := Action.copy (.reg 0) (.slot 1) false
  let b := Action.copy (.reg 1) (.slot 2) false
  let rows : List Action := if swap then [a,b,quotient,load,.ret 3] else [a,b,load,quotient,.ret 3]
  memoryBlock rows
    (.perform 2 op [.input 0,.input 1] (fun _ =>
      .perform 3 div vs (fun _ => .ret (apply div vs))) (some 0))

theorem source_aggregate_bounds :
    sliceGuard .checked false = true ∧ sliceGuard .proved false = false := by decide +kernel

theorem source_aggregate_order :
    sliceGuard .checked true = false ∧ sliceGuard .proved true = false := by decide +kernel

private def dropArm : List Nat → List Action
  | [] => [.ret 0]
  | j::js => .drop j :: dropArm js

-- Only one arm returns early. Both still have to release each owner
-- once, in the order selected by the source continuation.
private def releaseOrder (early normal : List Nat) : Bool :=
  let arm := fun b js => controlBlock 0 b (dropArm js)
  let code := controlBlock 0 0 [.copy (.reg 0) (.slot 0) false,.branch 0 1 2] ++
    arm 1 early ++ arm 2 normal
  let exit := fun i j _ => Flow.drop i (.input i) fun _ => .drop j (.input j) fun _ => .ret (.input 0)
  validates ⟨code,fun _ j => some j⟩ 0 3 (.test (.input 0) (exit 2 1) (exit 1 2))

theorem source_aggregate_cleanup :
    releaseOrder [2,1] [1,2] = true ∧ releaseOrder [2] [1,2] = false ∧
    releaseOrder [1,2] [1,2] = false ∧ releaseOrder [2,1] [1,1] = false := by decide +kernel

private def fixedView : Source.Selection :=
  ⟨.linux64,⟨[],[Source.bytes "memory",Source.bytes "fixed"]⟩,[],
   [("input.blood",Source.bytes "namespace memory\npub fn fixed(xs: [u8; 8], i: u64) -> u8 { xs[i] }")]⟩

-- In the actual v33 LoadPlace, edit both copies of the bounds mode.
private def fixedWire : List Nat := fixture% "source/memory/fixed"
theorem source_aggregate_wire :
    check fixedView fixedWire = true ∧
    check fixedView ((fixedWire.set 239 1).set 249 1) = false := by decide +kernel

end

section
open Oath.Source.Compose
open Oath.BIR.Generic (Action)

theorem source_compose_sidecar (s : Source.Selection) (p : Ground.GroundGate.Pair)
    (middle : List Nat) (x : Nat) (xs : List Nat) :
    Ground.link stage (edit p) s p.candidate (middle,x::xs,()) = false := rfl

theorem source_compose_substitution (s : Source.Selection) (p : Ground.GroundGate.Pair)
    (wrong : middle ≠ p.original) (hint : List Nat) :
    Ground.link stage (edit p) s p.candidate (middle,hint,()) = false := by
  simp [Ground.link,edit,wrong]

-- A freshly reconstructed link for the wrong entry, or with both
-- copies of a bounds guard erased, fails at the source stage.
theorem source_compose_wire :
    check fixedView fixedWire = true ∧
    check {fixedView with entry := rootFn} fixedWire = false ∧
    check fixedView ((fixedWire.set 239 1).set 249 1) = false := by decide +kernel

private def firstFault (swap : Bool) (mode : BIR.Bounds) (index : Nat) : Bool :=
  let shape : Generic.Shape := ⟨8,.slice none⟩
  let load := Action.guard (.load 2 0 index shape) mode
  let div := Action.guard (.arithmetic 3 byteTy .div 1 1) .checked
  let rows : List Action := [.copy (.reg 0) (.slot 1) false,.copy (.reg 1) (.slot 2) false,
    if swap then div else load,if swap then load else div,.ret 3]
  let read := Source.Aggregate.Op.read (.array shape)
  let op := Source.Aggregate.Op.calc (.checked byteTy .div)
  let args := [Source.Aggregate.Value.input 2,.input 2]
  let t := Source.Aggregate.Flow.perform 2 read [.input 0,.input 1] (fun _ =>
    .perform 3 op args (fun _ => .ret (Source.Aggregate.apply op args))) (some 0)
  Indexed.validates ⟨⟨controlBlock 0 0 rows,fun _ i => some i⟩,3⟩ 0 3 t

theorem source_compose_order :
    firstFault false .checked 0 = true ∧ firstFault true .checked 0 = false ∧
    firstFault false .proved 0 = false ∧ firstFault false .checked 1 = false := by decide +kernel

theorem source_compose_cleanup :
    projectField 5 0 = false ∧ releaseOrder [2] [1,2] = false :=
  ⟨source_aggregate_fields.2.1,source_aggregate_cleanup.2.1⟩

private def latchRoom (op : Source.Scalar.Pure) (branch latch : Bool) : Bool :=
  let i := Source.Aggregate.Value.input 0
  let test := fun k => Bounds.expr (.binary byteTy k) i (.input 1)
  let fs := Bounds.assumeTest [] (test op) branch
  let fs := if latch then Bounds.assumeTest fs (test .eq) false else fs
  Bounds.inferred fs byteTy .add i (.word 1)

theorem source_compose_latch :
    latchRoom .ge false false = true ∧ latchRoom .ge true false = false ∧
    latchRoom .le true false = false ∧ latchRoom .le true true = true ∧
    latchRoom .lt false true = false := by decide +kernel

theorem source_compose_back_edge :
    Indexed.maintains [(0,.word 254)] [] [(0,⟨0,254⟩)] = true ∧
    Indexed.maintains [(0,.word 255)] [] [(0,⟨0,254⟩)] = false ∧
    Indexed.maintains [(0,.input 1)] (Indexed.ledger [(0,⟨0,254⟩)]) [(0,⟨0,254⟩)] = false :=
  by decide +kernel

-- Every neutral arithmetic row quiets a signaling input, irrespective
-- of the permitted quiet payload. A bit-preserving move cannot do so.
theorem source_compose_neutral (k y : Nat) (op : 16 ≤ k ∧ k ≤ 19) :
    ¬(Source.Numeric.Real.binary .f32 k).Allows
      (Generic.FP.binary .f32 k 0x7f800001 y) 0x7f800001 := by
  intro same
  exact Source.Numeric.no_elision op same (by constructor <;> decide)

end

section
open Oath.X64 Checks.X64Elf

theorem x64_header :
    (ElfHeader.profile (header.set 0 0).toArray).isNone = true ∧
    (ElfHeader.profile (header.set 4 1).toArray).isNone = true ∧
    (ElfHeader.profile (header.set 5 2).toArray).isNone = true ∧
    (ElfHeader.profile (header.set 6 2).toArray).isNone = true ∧
    (ElfHeader.profile (header.set 16 2).toArray).isNone = true ∧
    (ElfHeader.profile (header.set 18 3).toArray).isNone = true ∧
    head.valid 2087 = false ∧ ({head with phoff := 2040}).valid 2088 = false := by decide +kernel

theorem x64_segments :
    ({text with offset := 2080}).valid head 2088 = false ∧
    ({text with flags := 7}).valid head 2088 = false ∧
    ({rx with offset := 0x1290}).valid 2088 0 = false ∧
    ({rx with flags := 7}).valid 2088 0 = false ∧
    ({rx with memsz := 63}).valid 2088 0 = false ∧
    rx.separated {rw with addr := 0x1290} = false ∧
    rx.separated {rw with offset := 0x2a0} = false ∧
    rx.fileOffset 0x12cf 2 = none ∧ (layout.fileOffset 0x2280 1).isNone = true := by decide +kernel

theorem x64_exports :
    (selectExport [fn] [103]).isNone = true ∧ (selectExport [] [102]).isNone = true ∧
    (selectExport [fn,fn] [102]).isNone = true ∧
    ({fn with binding := 2}).inText text = false ∧ ({fn with visibility := 2}).inText text = false ∧
    ({fn with shndx := 6}).inText text = false ∧ ({fn with size := 0}).inText text = false ∧
    ({fn with size := 18}).inText text = false ∧
    (layout.resolve #[] [{fn with visibility := 0}] false 0 0x2318 1 3 0).isNone = true := by
  decide +kernel

theorem x64_relocations :
    (layout.resolve #[] [fn] false 0 0x2318 42 3 0).isNone = true ∧
    (layout.resolve #[] [fn] false 0 0x2318 1 9 0).isNone = true ∧
    (layout.resolve #[] [fn] false 0 0x2318 1 3 17).isNone = true ∧
    (layout.resolve #[] [fn] false 0 0x1290 1 3 0).isNone = true ∧
    (layout.resolve #[] [fn] false 0 0x2330 1 3 0).isNone = true ∧
    (layout.relative 0x2300 0x2280).isNone = true ∧
    pairs Relocation.separated [⟨0x2320,16,.tlsModule 0,none⟩,⟨0x2328,8,.image 0x1290,none⟩] =
      false := by decide +kernel

theorem x64_branch :
    (overriddenTransfers.all fun bs => (Boundary.walk bs 0x1290 0 [] bs.size).isNone) = true ∧
    (Boundary.walk #[0xfe,0xd0] 0x1290 0 [] 2).isNone = true ∧
    (Boundary.walk #[0x75] 0x1290 0 [] 1).isNone = true ∧
    Boundary.valid layout text fn [] [⟨0x1290,2,.branch 0x1291⟩,⟨0x1292,1,.other⟩]
      ⟨0x1290,2,.branch 0x1291⟩ = false := by decide +kernel

open Checks.X64Decode

theorem x64_opcode :
    invalid [[0x62,0,0,0,0],[0x0f,0xff,0xc0],[0xc7,0xc8,0,0,0,0],
      [0xfe,0xd0],[0xfe,0xd8],[0xfe,0xe0],[0xfe,0xe8],[0xfe,0xf0],[0xfe,0xf8]] = true := by
  decide +kernel

theorem x64_truncation :
    invalid [[],[0x0f],[0x48,0x89],[0x8b,4],[0x8b,0x84,0x81,1,2,3],
      [0x81,0xc0,1,2,3],[0xc5],[0xc5,0xec],[0xc4,0x43],[0xc4,0x43,0x79],
      [0xc4,0x43,0x79,4],[0xc4,0x43,0x79,4,0xd0]] = true ∧
    (decodeAt #[0xcc,0x48,0x89,0xe5] 1 3).isNone = true ∧
    (decodeAt #[0xc3] 0 2).isNone = true := by decide +kernel

theorem x64_prefix :
    invalid (overriddenTransfers.map Array.toList) = true ∧
    invalid [0x66::pad,List.replicate 16 0x66 ++ [0x90],[0x66,0x66,0x89,0xd8],
      [0xf3,0xf3,0x0f,0x10,0xc0],[0xf2,0xf3,0x0f,0x10,0xc0],[0x48,0x41,0x89,0xc0],
      [0x48,0xc5,0xec,0x58,0xcb],[0x66,0xc5,0xec,0x58,0xcb],[0xc5,0xec,0x10,0xc0],
      [0xc5,0xee,0x58,0xc0],[0xc4,0xe0,0x7d,0x58,0xc0]] = true := by decide +kernel

-- Each proposed start is individually readable. They cannot both own
-- the same two bytes of the entry.
theorem x64_overlap :
    (decodeAt #[0x48,0x89,0xd8] 0 3).isSome = true ∧
    (decodeAt #[0x48,0x89,0xd8] 1 3).isSome = true ∧
    (agree 0x1000 [0x48,0x89,0xd8] [⟨0x1000,3,.other⟩,⟨0x1001,2,.other⟩]).isNone = true := by
  decide +kernel

theorem x64_interior :
    (decodeStream 0x1000 [0x75,1,0x48,0x89,0xc0,0xc3]).isNone = true ∧
    (decodeStream 0x1000 [0xe8,1,0,0,0,0x48,0x89,0xc0,0xc3]).isNone = true ∧
    (decodeStream 0x1000 [0xc3,0xeb,0xff]).isNone = true ∧
    (decodeStream (2^64-1) [0xc3]).isNone = true := by decide +kernel

theorem x64_undefined : X64Machine.noFlags = true := by decide +kernel
theorem x64_permissions : X64Machine.noAccess = true := by decide +kernel
theorem x64_fetch : X64Machine.noFetch = true := by decide +kernel
theorem x64_exceptions : X64Machine.exceptions = true := by decide +kernel
theorem x64_clobber : X64Machine.badReturn = true := by decide +kernel

theorem x64_swapped : X64Vector.wrongOrder = true := by decide +kernel
theorem x64_indefinite : X64Vector.invalidTrunc = true := by decide +kernel
theorem x64_neutral : X64Vector.badElision = true := by decide +kernel
theorem x64_mxcsr : X64Vector.badControl = true := by decide +kernel
theorem x64_mask : X64Vector.badMask = true := by decide +kernel

theorem x64_saved : X64ABI.clobbered = true := by decide +kernel
theorem x64_sentinel : X64ABI.aliasZero = true := by decide +kernel
theorem x64_trap_code : X64ABI.wrongCode = true := by decide +kernel
theorem x64_unwind : X64ABI.bypassReset = true := by decide +kernel
theorem x64_probe : X64ABI.missingPage = true := by decide +kernel

theorem x64_offset : X64Structural.badOffset = true := by decide +kernel
theorem x64_wrong_code : X64Structural.badCode = true := by decide +kernel
theorem x64_call_removed : X64Structural.droppedCall = true := by decide +kernel
theorem x64_bad_frame : X64Structural.brokenFrame = true := by decide +kernel

theorem x64_regions : X64Storage.overlap = true := by decide +kernel
theorem x64_guard_page : X64Storage.missingPage = true := by decide +kernel
theorem x64_descriptor : X64Storage.invalid = true := by decide +kernel
theorem x64_low_word : X64Storage.truncated = true := by decide +kernel
theorem x64_stride : X64Storage.wrongStride = true := by decide +kernel
theorem x64_width : X64Storage.wrongWidth = true := by decide +kernel
theorem x64_displacement : X64Storage.displacement = true := by decide +kernel
theorem x64_proof_gap : X64Storage.badProof = true := by decide +kernel

theorem x64_after_drop : X64Heap.afterDrop = true := by decide +kernel
theorem x64_retired : X64Heap.stale = true := by decide +kernel
theorem x64_missing : X64Heap.missing = true := by decide +kernel
theorem x64_unavailable :
    ¬ Structural.Heap.Contract X64Heap.rt (fun _ _ _ => False) := X64Heap.unavailable
theorem x64_static_chain :
    ¬ Structural.Heap.Contract X64Heap.rt (fun _ _ y => y.machine.core.regs.read GP.r10 = some 0) :=
  X64Heap.clobbered
theorem x64_collision : X64Heap.collision = true := by decide +kernel
theorem x64_heap_bounds : X64Heap.bounds = true := by decide +kernel
theorem x64_empty_pop : X64Heap.emptyPop = true := by decide +kernel
theorem x64_heap_store : X64Heap.changed false = true := by decide +kernel
theorem x64_service_call : X64Heap.changed true = true := by decide +kernel

theorem x64_elided : X64Numeric.elided = true := by decide +kernel
theorem x64_quiet_copy : X64Numeric.exact = true := by decide +kernel
theorem x64_reversed : X64Numeric.reversed = true := by decide +kernel
theorem x64_reassociated : X64Numeric.reassociated = true := by decide +kernel
theorem x64_saturation : X64Numeric.invalidClamp = true := by decide +kernel
theorem x64_float_opcode : X64Numeric.scalarMutation = true := by decide +kernel
theorem x64_simd_opcode : X64Numeric.vectorMutation = true := by decide +kernel

end

section
open Oath.X64.Structural.DSO

theorem x64_dso_code (ok : emitElf m = some elf) :
    ¬ ValidatorAccepts m (elf.setIfInBounds 0x1fe0 0x90) :=
  X64Shared.replace ok (X64Shared.first ok) (by decide)

theorem x64_dso_type (ok : emitElf m = some elf) :
    ¬ ValidatorAccepts m (elf.setIfInBounds 16 2) :=
  X64Shared.replace ok (X64Shared.fields ok).1 (by decide)

theorem x64_dso_writable (ok : emitElf m = some elf) :
    ¬ ValidatorAccepts m (elf.setIfInBounds 180 7) :=
  X64Shared.replace ok (X64Shared.fields ok).2.1 (by decide)

theorem x64_dso_shift (ok : emitElf m = some elf) :
    ¬ ValidatorAccepts m (elf.setIfInBounds 0x268 0xe1) :=
  X64Shared.replace ok (X64Shared.fields ok).2.2 (by decide)

theorem x64_dso_zero (h : Invocation p t a r) (caught : r.answer = .trap k) :
    r.out.core.regs.read X64.GP.rax = some 0 ∧
      ∃ tls, a.thread.slots.read r.out.core.mem = some tls ∧
        tls.code = X64.Trap.code k ∧ tls.observe 0 ≠ some (.normal 0) := by
  obtain ⟨_,_,_,tls,word,read,reg,seen,_⟩ := abi h
  rw [caught] at seen
  obtain ⟨rfl,code,ne⟩ := X64.TLS.sentinel seen
  exact ⟨reg,tls,read,code,ne⟩

theorem x64_dso_bypass : X64Shared.bypass = true := by decide +kernel
theorem x64_dso_reserved :
    [14,15,16,17,18,19].all (fun i => (X64.Trap.ordinal i).isNone &&
      (X64.TLS.observe ⟨0,false,i+1⟩ 0).isNone) = true := by decide +kernel
theorem x64_dso_elision : X64Shared.elision = true := by decide +kernel
theorem x64_dso_active : X64Shared.pending = true := by decide +kernel

end

section
open Oath.X64.LLVM

theorem x64_llvm_arithmetic : X64LLVM.arithmetic = true := by decide +kernel
theorem x64_llvm_flags : X64LLVM.flags = true := by decide +kernel
theorem x64_llvm_partial : X64LLVM.clobber = true := by decide +kernel
theorem x64_llvm_reset : X64LLVM.reset = true := by decide +kernel
theorem x64_llvm_sentinel : X64LLVM.sentinel = true := by decide +kernel
theorem x64_llvm_dirty_bool : X64LLVM.dirtyBool = true := by decide +kernel

theorem x64_llvm_boolean (ok : validate bir elf name sidecar = true)
    (hit : check bir elf name = some c) :
    c.abi.width ≠ 1 ∧ ∀ p ∈ c.abi.inputs, p.width ≠ 1 := by
  obtain ⟨_,checked,proof⟩ := validated ok
  cases Option.some.inj (checked.symm.trans hit)
  obtain ⟨result,params⟩ := Bool.and_eq_true_iff.mp proof.valid
  constructor
  · intro one
    rw [one] at result
    split at result <;> contradiction
  · intro p mem one
    have width := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp params p mem)).1
    rw [one] at width
    contradiction

theorem x64_llvm_zero_getter (ok : X64.LLVM.Replay.invoke bir elf name h ρ m sidecar = some r)
    (zero : ∀ c g bytes ls start out, check bir elf name = some c →
      X64.selectExport c.image.elf.symbols (X64.ascii "blood_last_trap_code") = some g →
      c.image.atVA g.value g.size = some bytes → X64.decodeStream g.value bytes.toList = some ls →
      X64.LLVM.Replay.Returned c.image h ls start out → X64.SysV.returned start out = true →
      out.core.regs.read X64.GP.rax 32 = some 0) : r.answer ≠ .trap k := by
  intro trap
  obtain ⟨_,_,_,_,_,_,hit,_,find,read,decode,steps,ret,code⟩ := X64LLVM.trapGetter ok trap
  exact Nat.succ_ne_zero _ (Option.some.inj
    (code.symm.trans (zero _ _ _ _ _ _ hit find read decode steps ret)))

theorem x64_llvm_jump (decode : Generic.V31.decodeModule bir = some m)
    (sel : select m name = some a) (read : X64.LLVM.Target.read elf name = some e)
    (src : sourceTree m a = some t) (target : X64.LLVM.Target.tree e a stale = some u)
    (bad : t.eval ρ = .trap k) (skipped : u.eval ρ = .normal x) :
    validate bir elf name (regenerate elf name) = false :=
  X64LLVM.changed decode sel read src target (ρ := ρ) (by rw [bad,skipped]; intro eq; cases eq) _

theorem x64_llvm_elision (op : X64.Neutral) (reply : Nat) :
    choose .f32 (X64.Neutral.result .f32 0x7f800042 op) reply ≠ 0x7f800042 :=
  X64LLVM.elided op (by decide) reply

theorem x64_llvm_hint (wrong : regenerate elf name ≠ some h) :
    validate bir elf name (some h) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
  exact wrong ((checked hit).2 h rfl)

theorem x64_llvm_erased (accept : Nat → Hint → Bool)
    (ok : ∀ a ∈ [(4,false),(4,true)], ∀ h, accept a.1 h = true → Ground.nonnegative a)
    (sidecar : Hint) : accept 4 sidecar = false :=
  (Ground.erasedSign accept ok sidecar).2.2

theorem x64_loop_stride : X64Loops.stride = true := by decide +kernel
theorem x64_loop_latch : X64Loops.latch 1 = some true ∧ X64Loops.latch 2 = none := by decide +kernel
theorem x64_loop_overshoot (d : Nat) (big : 2 ≤ d) :
    0 < 1 ∧ 0+d ≠ 1 ∧ ¬ 0+d < 1 := by
  rw [Nat.zero_add]
  exact ⟨by decide,Nat.ne_of_gt big,Nat.not_lt_of_ge (Nat.le_of_lt big)⟩
theorem x64_loop_flags : X64Loops.flags = true := by decide +kernel
theorem x64_loop_subtractions : X64Loops.probes = true := by decide +kernel
theorem x64_loop_split : X64Loops.splitProbe = true := by decide +kernel
theorem x64_loop_footprint : X64Loops.footprint = true := by decide +kernel
theorem x64_loop_sidecar (failed : Loops.validate bir elf name = false) :
    Loops.validate bir elf name (regenerate elf name) = false := by
  cases regenerate elf name with
  | none => exact failed
  | some h => exact X64Loops.regenerated failed h

theorem x64_loop_erased (check : Nat → Option Hint → Bool)
    (sound : ∀ a ∈ [(4,false),(4,true)], ∀ h, check a.1 h = true → Ground.nonnegative a)
    (elf name) : check 4 (regenerate elf name) = false :=
  (Ground.erasedSign check sound _).2.2

theorem x64_calls_registers : X64Calls.registers = true := by decide +kernel
theorem x64_calls_stack : X64Calls.stack = true := by decide +kernel
theorem x64_calls_second : X64Calls.second = true := by decide +kernel
theorem x64_calls_controls : X64Calls.controls = true := by decide +kernel
theorem x64_calls_reductions : X64Calls.reductions = true := by decide +kernel

theorem x64_calls_caller {s : Generic.State} (stack : s.saved = c::cs)
    (seen : Calls.Sees p .contract (.stop s reason,w) (.trap 4)) :
    reason ≠ .denied ∧ ∀ other o, other ≠ c.id → reason ≠ .trap 4 o (some other) := by
  rw [Calls.caller_blame stack seen]
  constructor
  · intro h; cases h
  · intro other o ne h
    cases h
    exact ne rfl

theorem x64_calls_mutation (elf : X64.Bytes) (offset : Nat) (replacement : UInt8)
    {b : X64.LLVM.Arch.World}
    (file : Calls.image (elf.setIfInBounds offset replacement) name = some b.image)
    (decode : Generic.V31.decodeModule bir = some src)
    (signature : select src name = some a)
    (init : X64.LLVM.Arch.Installed b h a)
    (safe : Loops.Safe b (-4096) b.start.core.mem) (loaded : Calls.Loaded b)
    (path : Ground.Path (Calls.Step b.image h) {state := {cpu := b.start}} n t)
    (done : t.state.done = true)
    (bad : ¬ Calls.Agrees ⟨src,b.image,a⟩ b h t) :
    let edited := elf.setIfInBounds offset replacement
    Calls.validate bir edited name (Calls.regenerate edited name) = false :=
  X64Calls.regenerated (X64Calls.mismatch file decode signature init safe loaded path done bad)

end

section
open Oath.Ground Oath.X64.LLVM.Fallback

theorem ground_fallback_order : X64Fallback.ordering = true := by decide +kernel
theorem ground_fallback_failure : X64Fallback.failures = true := by decide +kernel
theorem ground_fallback_substitution : X64Fallback.substitutions = true := by decide +kernel

theorem ground_fallback_duplicate {T H F : Type} {p : Ledger.Policy T H F} {s : Ledger.Batches}
    {log : List (Ledger.Row T)} (twice : s.flatten = u ++ k :: (v ++ k :: w)) :
    ¬Ledger.Audit p f s log :=
  Ledger.duplicate twice

theorem ground_fallback_eof {T H F : Type} {p : Ledger.Policy T H F} {f : Ledger.Batches}
    {log : List (Ledger.Row T)} (wrong : log.map Ledger.Row.key ≠ f.flatten) :
    ¬Ledger.Audit p f s log := fun ok => wrong (Ledger.exactInput ok).2.2

theorem x64_fallback_failed {c : Consumer} (due : GroundFallback.due (driver c.source) k offer = true)
    (failed : emit k = none) :
    build c.source k offer = ⟨true,some k,none⟩ ∧ publish c k offer sent st = false := by
  have miss : build c.source k offer = ⟨true,some k,none⟩ := by
    apply GroundFallback.failed due
    intro file proof hit
    change emit k = some _ at hit
    rw [failed] at hit
    contradiction
  refine ⟨miss,Bool.eq_false_iff.mpr fun ok => ?_⟩
  have selected := (published ok).2.2.2.1
  rw [miss] at selected
  contradiction

theorem x64_fallback_dirty {st : Stage} (dirty : st.entries ≠ [filename] ∨ st.hint ≠ none) :
    publish c k offer sent st = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨files,hint,_⟩ := published ok
  exact dirty.elim (· files) (· hint)

theorem x64_fallback_byte {c : Consumer} {st : Stage} {elf : X64.Bytes}
    (selected : (build c.source k offer).output = some (r,elf))
    (pos : i < elf.size) (ne : byte ≠ elf[i])
    (edit : st.artifact.file = elf.set i byte) : publish c k offer sent st = false := by
  apply X64Fallback.changed selected
  intro same
  have h := congrArg (fun b : X64.Bytes => b[i]?) (edit.symm.trans same)
  apply ne
  simpa only [Array.getElem?_set_self,getElem?_pos elf i pos,Option.some.injEq] using h

theorem x64_fallback_sidecar (failed : fast k elf none = false) :
    fast k elf (X64.LLVM.regenerate elf name) = false ∧
    fast k elf (X64.LLVM.Calls.regenerate elf name) = false := by
  have all (h : Option X64.LLVM.Hint) : fast k elf h = false := by
    cases h with
    | none => exact failed
    | some index => exact X64Fallback.regenerated failed index
  exact ⟨all _,all _⟩

end

section
open Oath.X64.Replay
variable {p q : X64.Replay.Pin} {s : SourceStage} {reader : Reader} {digest : Digest}
  {w : Witness} {hint : Option Index}

theorem x64_replay_hidden (same : q.file = p.file) (entry : q.entry = p.entry)
    (different : q.source ≠ p.source) :
    X64.Replay.check s reader digest p q w q.index = false :=
  (X64Replay.hidden same entry different).2 _

theorem x64_replay_compose
    (failed : Oath.Source.Compose.stage p.source p.links.verified.original [] = false) :
    X64.Replay.check composed reader digest p q w hint = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,proof,_⟩ := end_to_end ok
  have gate := (delivered (Bool.and_eq_true_iff.mp ok).2).1
  have source := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1).1).2
  exact Bool.false_ne_true (failed.symm.trans (composed_sound source proof.square.original).1)

theorem x64_replay_pin (changed : q.lock ≠ p.lock ∨ q.toolchain ≠ p.toolchain ∨
    q.widths ≠ p.widths ∨ q.installation ≠ p.installation) :
    X64.Replay.check s reader digest p q w hint = false := by
  apply substituted
  rintro rfl
  rcases changed with h|h|h|h <;> exact h rfl

theorem x64_replay_batch (changed : q.links.verified.original ≠ p.links.verified.original ∨
    q.links.verified.requests ≠ p.links.verified.requests ∨
    q.links.verified.candidate ≠ p.links.verified.candidate ∨ q.links.release ≠ p.links.release) :
    X64.Replay.check s reader digest p q w hint = false := by
  apply substituted
  rintro rfl
  rcases changed with h|h|h|h <;> exact h rfl

theorem x64_replay_byte (pos : i < p.file.size) (diff : byte ≠ p.file[i])
    (edit : q.file = p.file.set i byte) : X64.Replay.check s reader digest p q w hint = false := by
  apply substituted
  intro same
  have h := congrArg (fun b : X64.Bytes => b[i]?) (edit.symm.trans (congrArg Pin.file same))
  apply diff
  simpa only [Array.getElem?_set_self,getElem?_pos p.file i pos,Option.some.injEq] using h

theorem x64_replay_witness (failed : authority reader p w = false ∨
    permits p.name p.widths p.links.verified w.plans = false) :
    X64.Replay.check s reader digest p q w hint = false := by
  apply X64Replay.cached
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨tests,auth⟩ := Bool.and_eq_true_iff.mp ok
  have flow := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tests).2).1
  rcases failed with h|h
  · exact Bool.false_ne_true (h.symm.trans auth)
  · exact Bool.false_ne_true (h.symm.trans flow)

end

def doubleBIR : List Nat := fixture% "double"
def branchBIR := flipBranch (fixture% "midpoint_u32")
def squareBIR := squareBytes doubleBIR
def repeatedBIR : List Nat := fixture% "repeated"
def firstBIR : List Nat := fixture% "first"
def riseBIR : List Nat := fixture% "rise"
def fieldBIR : List Nat := fixture% "field"
def readBIR : List Nat := fixture% "views/read"
def callBIR : List Nat := fixture% "views/call"
def cellsBIR : List Nat := fixture% "owned/cells"
def nestBIR : List Nat := fixture% "owned/nest"
def scalarMoveBIR : List Nat := fixture% "scalar_move"
def mutMoveBIR : List Nat := fixture% "mut_move_param"
def recedeBIR : List Nat := fixture% "recede"
def recedeMoveBIR : List Nat := fixture% "recede_move"
def recedeChainBIR : List Nat := fixture% "recede_chain"
def idHelperBIR : List Nat := fixture% "id_helper"
def idBoolBIR : List Nat := fixture% "id_bool2"
def readBoolBIR : List Nat := fixture% "arg_bool_caller"
def moveBoolBIR : List Nat := fixture% "call_move_bool"
def topBIR : List Nat := fixture% "top"
def reorderedBIR : List Nat := fixture% "reordered"
def relayBIR : List Nat := fixture% "relay"
def bisectBIR : List Nat := fixture% "bisect"
def splitBIR : List Nat := fixture% "split"
def remainingBIR : List Nat := fixture% "remaining"
def restrictedBIR : List Nat := fixture% "restricted"

-- Check the linked bytes through the generic machine, including the
-- high-word midpoint and both outcomes of its entry requirement.
def midpointBIR : List Nat := fixture% "midpoint_u32"
def parityBIR : List Nat := fixture% "words/parity"
def clipBIR : List Nat := fixture% "words/clip"
def rightBIR : List Nat := fixture% "words/right"

theorem generic_midpoint :
    Scalars.Executes midpointBIR [4294967290,4294967295] .contract (.word 4294967292) ∧
    Scalars.Executes midpointBIR [3,3] .contract .denied ∧
    Scalars.Executes midpointBIR [3,3] .frozen (.trap 4 (some 0)) := by
  exact ⟨Scalars.linked_reached (n := 44) (by decide +kernel),
    Scalars.linked_reached (n := 5) (by decide +kernel),
    Scalars.linked_reached (n := 5) (by decide +kernel)⟩

theorem generic_words :
    Scalars.Executes parityBIR [260] .contract (.word 1) ∧
    Scalars.Executes clipBIR [257] .contract (.word 256) ∧
    Scalars.Executes rightBIR [8] .contract (.trap 2 (some 2)) := by
  exact ⟨Scalars.linked_reached (n := 12) (by decide +kernel),
    Scalars.linked_reached (n := 7) (by decide +kernel),
    Scalars.linked_reached (n := 4) (by decide +kernel)⟩

theorem generic_arrays :
    Arrays.Executes cellsBIR [.word 1] (.word 0) ∧
    Arrays.Executes cellsBIR [.word 3] (.word 1) ∧
    Arrays.Executes nestBIR [.word 3] (.trap 3 (some 20)) ∧
    Arrays.Executes (nestBIR.set 883 1) [.word 3] (.gap (some 20)) := by
  exact ⟨Arrays.linked_reached (n := 21) (by decide +kernel),
    Arrays.linked_reached (n := 21) (by decide +kernel),
    Arrays.linked_reached (n := 55) (by decide +kernel),
    Arrays.linked_reached (n := 55) (by decide +kernel)⟩

theorem generic_views :
    Arrays.Executes readBIR [.slice 32 []] (.trap 3 (some 1)) ∧
    Arrays.Executes (Arrays.bounded readBIR 2) [.slice 32 [2,3,4]] (.word 1) ∧
    Arrays.Executes callBIR [.slice 32 []] (.word 1) ∧
    Arrays.Executes callBIR [.slice 32 [2,3,4]] (.word 0) := by
  exact ⟨Arrays.linked_reached (n := 2) (by decide +kernel),
    Arrays.linked_reached (n := 6) (by decide +kernel),
    Arrays.linked_reached (n := 9) (by decide +kernel),
    Arrays.linked_reached (n := 31) (by decide +kernel)⟩

theorem generic_view_refusal :
    Arrays.Executes (Arrays.bounded readBIR 1) [.slice 32 [2,3,4]] (.gap (some 1)) ∧
    Arrays.Executes (Arrays.proved readBIR) [.slice 32 [2,3]] (.gap (some 1)) ∧
    (Generic.V31.decode (Arrays.writeView readBIR)).isNone = true ∧
    Arrays.unsupported readBIR [.slice 8 [2]] = true := by
  exact ⟨Arrays.linked_reached (n := 2) (by decide +kernel),
    Arrays.linked_reached (n := 2) (by decide +kernel),by decide +kernel,by decide +kernel⟩

def transferBIR : List Nat := fixture% "transfer"
def changeBIR : List Nat := fixture% "change"
def loanBIR : List Nat := fixture% "loan"
def borrowBIR : List Nat := fixture% "borrow"
def trackBIR : List Nat := fixture% "track"

theorem generic_vec :
    Storage.transfer transferBIR = true ∧ Storage.change changeBIR = true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

theorem generic_storage_refusal : Storage.invalidTransfer transferBIR = true := by decide +kernel

theorem generic_sink_drop : Storage.sinkDrop transferBIR = true := by decide +kernel

theorem generic_loans : Storage.loan loanBIR = true := by decide +kernel

theorem generic_borrow :
    Storage.borrow borrowBIR = true ∧ Storage.track trackBIR = true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

def fieldsBIR : List Nat := fixture% "aggregates/fields"
def payloadBIR : List Nat := fixture% "aggregates/payload"
def seedsBIR : List Nat := fixture% "aggregates/seeds"
def bakedBIR : List Nat := fixture% "aggregates/baked"
def textBIR : List Nat := fixture% "aggregates/text"
def enumBIR : List Nat := fixture% "enum"
def lightBIR : List Nat := fixture% "light"

theorem generic_fields :
    Aggregates.fields fieldsBIR = true ∧
    Arrays.Executes (fieldsBIR.set 376 3) [.word 42] (.word 59) := by
  exact ⟨by decide +kernel, Arrays.linked_reached (n := 22) (by decide +kernel)⟩

theorem generic_variants :
    Arrays.Executes payloadBIR [.word 37] (.word 37) ∧
    Aggregates.borrowed enumBIR = true ∧ Aggregates.copied lightBIR = true ∧
    Aggregates.inactive enumBIR = true := by
  exact ⟨Arrays.linked_reached (n := 16) (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem generic_baked :
    Arrays.Executes seedsBIR [.word 0] (.word 16) ∧
    Arrays.Executes (Aggregates.reordered seedsBIR) [.word 1] (.word 22) ∧
    Arrays.Executes bakedBIR [.word 2] (.word 20) ∧
    Arrays.Executes (bakedBIR.set 385 97) [.word 2] (.word 17) := by
  exact ⟨Arrays.linked_reached (n := 28) (by decide +kernel),
    Arrays.linked_reached (n := 28) (by decide +kernel),
    Arrays.linked_reached (n := 36) (by decide +kernel),
    Arrays.linked_reached (n := 36) (by decide +kernel)⟩

theorem generic_text :
    Aggregates.Observes textBIR 2 (.word 169) ∧
    Aggregates.Observes textBIR 3 (.trap 3 (some 14)) ∧
    Aggregates.Observes (textBIR.set 483 1) 3 (.gap (some 14)) := by
  exact ⟨Aggregates.byte_reached (n := 17) (by decide +kernel),
    Aggregates.byte_reached (n := 14) (by decide +kernel),
    Aggregates.byte_reached (n := 14) (by decide +kernel)⟩

theorem generic_data_refusal :
    (Generic.V31.decode (fieldsBIR.set 376 4)).isNone = true ∧
    Aggregates.isOpen (fieldsBIR.set 376 5) 0 5 = true ∧
    Aggregates.isOpen (payloadBIR.set 461 1) 0 1 = true ∧
    Aggregates.isOpen (seedsBIR.set 390 97) 5 0 = true ∧
    Aggregates.isOpen (seedsBIR.set 423 1) 5 0 = true ∧
    Aggregates.textBounds textBIR = true := by
  repeat' apply And.intro
  all_goals decide +kernel

def nestedBIR : List Nat := fixture% "nested"

open Generic in
theorem generic_helper :
    ∃ m, V31.decodeModule nestedBIR = some m ∧
      ∀ (s : Generic.State) x (w : World), point s = CallStack.site →
        s.frame.get (.reg 10) = some (.word x) → x < 2^64 →
        Reachable m.image.code (.run s,w) (.run (write s 11 x),w) ∧
        Step (dispatch m.summaryCode) (.run s,w) (.run (write s 11 x),w) := by
  have checked : (V31.decodeModule nestedBIR).any CallStack.helpers = true := by decide +kernel
  cases h : V31.decodeModule nestedBIR with
  | none => rw [h] at checked; contradiction
  | some m =>
    rw [h] at checked
    exact ⟨m,rfl,fun _ _ w atCall actual small => CallStack.helper_return (m := m) checked atCall actual small w⟩

theorem generic_nested :
    CallStack.nested nestedBIR = true ∧
    Arrays.Executes nestedBIR [.word 37] (.word 37) ∧
    Scalars.Executes nestedBIR [101] .contract .denied ∧
    Scalars.Executes nestedBIR [101] .frozen (.trap 4 (some 0)) := by
  exact ⟨by decide +kernel,Arrays.linked_reached (n := 32) (by decide +kernel),
    Scalars.linked_reached (n := 15) (by decide +kernel),Scalars.linked_reached (n := 15) (by decide +kernel)⟩

theorem generic_blame :
    CallStack.blame callBIR = true ∧
    Arrays.Executes (CallStack.leafTrap nestedBIR 4) [.word 37] (.trap 4 (some 0) (some 1)) ∧
    Arrays.Executes (CallStack.leafTrap nestedBIR 5) [.word 37] (.trap 5 (some 42)) := by
  exact ⟨by decide +kernel,Arrays.linked_reached (n := 20) (by decide +kernel),
    Arrays.linked_reached (n := 20) (by decide +kernel)⟩

theorem generic_call_refusal :
    CallStack.mismatches nestedBIR = true ∧ CallStack.noSummary nestedBIR = true := by
  exact ⟨by decide +kernel,by decide +kernel⟩

def lanesBIR : List Nat := fixture% "lanes"

theorem generic_floats :
    Multisite.laneFrame lanesBIR = true ∧ Floats.scalarPrefix lanesBIR = true ∧
    Multisite.trackFrame trackBIR = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem generic_float_refusal :
    Floats.openTrack trackBIR = true ∧
    ¬ Generic.Batch.Authorized Floats.badCode [Floats.nextLoad] Floats.entry ∧
    ¬ Generic.Batch.Authorized (Floats.accessCode 6) [Floats.nextLoad] Floats.entry := by
  exact ⟨by decide +kernel,Floats.open_guard.2.2.2,Floats.converted_index.1⟩

def simdBIR : List Nat := fixture% "simd"

-- Both selections occur: for 4.0 the square wins, for 0.25 the square
-- root wins. For negative zero, selecting the square would lose the sign.
theorem generic_simd :
    (simdBIR.drop 101).take 13 ++ (simdBIR.drop 124).take 495 = lanesBIR ∧
    Simd.fragment lanesBIR = true ∧
    Scalars.Executes simdBIR [0x40800000] .contract (.word 0x42000000) ∧
    Scalars.Executes simdBIR [0x3e800000] .contract (.word 0x40800000) ∧
    Scalars.Executes simdBIR [0x80000000] .contract (.word 0x80000000) ∧
    Scalars.Executes simdBIR [0xbf800000] .contract (.word 0x7fc00000) := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  all_goals exact Scalars.linked_reached (n := 18) (by decide +kernel)

theorem generic_simd_refusal :
    Simd.openLink simdBIR = true ∧
    ¬ Generic.Batch.Authorized (Simd.guardCode 0) [Simd.nextLoad] (Simd.entry 0 1) ∧
    ¬ Generic.Batch.Authorized (Simd.guardCode 1) [Simd.nextLoad] (Simd.entry 2 1) ∧
    ¬ Generic.Batch.Authorized (Simd.guardCode 1) [Simd.nextLoad] (Simd.entry 0 (2^32)) := by
  obtain ⟨_,_,_,_,_,checked,mask,lane⟩ := Simd.open_guard
  exact ⟨by decide +kernel,checked,mask,lane⟩

section
open Certificates
open Oath.BIR.Generic.Scalar

-- Check the path reconstructed from the entire packed function, including
-- the shift guard, truncation width, bit mask and both sides of the join.
theorem generic_certificate :
    (∃ p l, Generic.V31.decodeModule clipBIR = some p ∧
      layout p (nameBytes "oath_input:demo.clip") = some l ∧
      Generic.Execution p.image.code (Generic.Scalar.start l (values [257]) .frozen)
        (.returned (.word 256))) ∧
    (∃ p l, Generic.V31.decodeModule parityBIR = some p ∧
      layout p (nameBytes "oath_input:demo.parity") = some l ∧
      Generic.Execution p.image.code (Generic.Scalar.start l (values [260]) .frozen)
        (.returned (.word 1))) :=
  ⟨runs (fuel := 7) (by decide +kernel),runs (fuel := 24) (by decide +kernel)⟩

theorem generic_move_certificate :
    (∃ p l, Generic.V31.decodeModule scalarMoveBIR = some p ∧
      layout p scalarMove.name = some l ∧
      Generic.Execution p.image.code (Generic.Scalar.start l (values [1]) .contract)
        (.returned (.word 1))) ∧
    LoopCertificates.Executes mutMoveBIR LoopCertificates.mutMoveParam.name [1] 0 .contract :=
  ⟨runs (fuel := 64) (by decide +kernel),
   LoopCertificates.runs (budget := 64) (fuel := 2) (by decide +kernel)⟩

-- Each mutation still decodes. Refuse it at layout selection, before
-- looking at the instructions that use the parameter or at either root.
theorem generic_inout_refusal :
    scalarMoveCases scalarMoveBIR (fun _ m => (layout m scalarMove.name).isSome) = true ∧
    LoopCertificates.loopMoveCases mutMoveBIR
      (fun _ m => (Generic.Loops.layout m LoopCertificates.mutMoveParam.name).isSome) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem generic_clause_refusal (h : Generic.Checked m D) :
    reordered.validate bytes fuel m = false ∧ impossible.validate bytes fuel m = false :=
  ⟨reordered_refused h,altered_refused h⟩

-- The two successor bytes of midpoint's entry branch are at 623 and
-- 624. Their reversal denies the admission witness and exposes a false
-- inferred subtraction on the opposite edge.
def reversedBIR := (midpointBIR.set 623 11).set 624 1

theorem generic_branch_refusal (h : Generic.Checked m D) :
    observed reversedBIR midpoint.name [0,1] 5 .contract = some .denied ∧
    observed reversedBIR midpoint.name [1,0] 8 .contract = some (.gap (some 23)) ∧
    midpoint.validate reversedBIR fuel m = false := by
  have denied : observed reversedBIR midpoint.name [0,1] 5 .contract = some .denied := by decide +kernel
  have gap : observed reversedBIR midpoint.name [1,0] 8 .contract = some (.gap (some 23)) := by decide +kernel
  obtain ⟨_,_,dec,sig,_,_,stop⟩ := observed_stop gap
  exact ⟨denied,gap,Generic.Scalar.Contract.refuse_fault h dec sig (witness_represents rfl) stop (by nofun)⟩

-- Corrupt only the tag of the original packed frame. Neither consumer
-- can substitute a path from another image, for any proof or allowance.
theorem generic_frame_refusal (c : Generic.Scalar.Contract) (b : Bounded) :
    c.validate (doubleBIR.set 119 177) fuel m = false ∧
    b.validate (doubleBIR.set 119 177) fuel m = false :=
  Generic.Scalar.malformed (by decide +kernel) c b

theorem generic_role_refusal (link : recover bytes guarded.name fuel = some a) :
    (Generic.rootAt m (m.length-2) ≠ some (guarded.roots (guarded.path a)).entry →
      guarded.validate bytes fuel m = false) ∧
    (Generic.rootAt m (m.length-1) ≠ some (guarded.roots (guarded.path a)).live →
      guarded.validate bytes fuel m = false) :=
  ⟨fun h => Generic.Scalar.Contract.refuse_root link (.inl h),
   fun h => Generic.Scalar.Contract.refuse_root link (.inr h)⟩

end

section
open LoopCertificates Generic.Loops

def nestName := Certificates.nameBytes "oath_input:demo.nest"
def cellsName := Certificates.nameBytes "oath_input:demo.cells"

-- Decode the original frames and run the certificate. The conclusion
-- concerns the machine, including the transfer from inner to outer body.
theorem generic_loop_certificate :
    Executes repeatedBIR repeated.name [1] 2 .frozen ∧ Executes nestBIR nestName [1] 1 .frozen :=
  ⟨runs (budget := 32) (fuel := 2) (by decide +kernel),
   runs (budget := 64) (fuel := 2) (by decide +kernel)⟩

-- The exit test itself needs a visit, even after the last false flag.
theorem generic_scan_certificate :
    Executes firstBIR flagContract.name [0,0,1,1,0,0,0,0] 2 .contract ∧
    Executes firstBIR flagContract.name flagContract.witness 8 .contract ∧
    resultFor firstBIR flagContract.name flagContract.witness 128 8 .contract = some .fault :=
  ⟨runs (budget := 128) (fuel := 3) (by decide +kernel),
   runs (budget := 128) (fuel := 9) (by decide +kernel),by decide +kernel⟩

theorem generic_scan_refusal (h : Generic.Checked m D) :
    Generic.Loops.Contract.validate flagContract (shortExit firstBIR) budget m = false := by
  have stop : Executes (shortExit firstBIR) flagContract.name flagContract.witness 7 .contract :=
    runs (budget := 128) (fuel := 8) (by decide +kernel)
  exact refuse_hit h stop (by decide +kernel) fun hit =>
    Nat.not_lt_zero 0 (hit.2.2 (by decide))

theorem generic_backedge_refusal (mem : cut ∈ plan.cuts) (absent : backs cut t = false) :
    Generic.Loops.reconstruct p plan budget ≠ some t :=
  missing_backedge mem absent

-- These two raw graphs would return zero after carrying the old
-- accumulator or a reset array. The canonical image returns two or one.
theorem generic_stale_refusal (h : Generic.Checked m D) :
    Bounded.validate (LoopCertificates.point repeated.name 1 0) repeatedBIR budget m = false ∧
    Bounded.validate (LoopCertificates.point nestName 1 0) nestBIR budget m = false :=
  ⟨refuse_point (steps := 31) (a := .word 2) h (by decide +kernel) (by nofun),
   refuse_point (steps := 60) (a := .word 1) h (by decide +kernel) (by nofun)⟩

theorem generic_extent_refusal {f : Store} (get : f.get (.slot i) = some (.bytes 2 a)) :
    Generic.Loops.bytes f i 3 = none := wrong_extent get (by decide)

theorem generic_store_refusal (h : Generic.Checked m D) (v : Nat) :
    Bounded.validate (LoopCertificates.point cellsName 4 v) cellsBIR budget m = false :=
  refuse_point (steps := 13) (a := .trap 3 (some 4)) h (by decide +kernel) (by nofun)

-- The first iteration at input 1 changes both components from (0,0)
-- to (1,2). Separate the two false premises: a constant measure with
-- a true invariant, and a decreasing measure with a false invariant.
def repeatedBody (e : Edge) (t : Generic.Loops.Path) (more : Resume) (s : Oath.BIR.Values) :=
  Generic.Loops.observe .frozen (Generic.Scalar.Bounded.inputs 1) 2 s
    (install (fun _ _ => .fault) e.key more) t

theorem generic_rank_refusal :
    ∃ e t, first repeatedBIR 32 = some (e,t) ∧
      ¬ Progress (repeatedBody e t) (fun _ => true = true) (fun _ => 0) (fun _ => True) :=
  probe_refuses (x := Generic.Scalar.Bounded.inputs 1) (fuel := 2)
    (inv := fun _ => true) (rank := fun _ => 0) (by decide +kernel)

theorem generic_invariant_refusal :
    ∃ e t, first repeatedBIR 32 = some (e,t) ∧
      ¬ Progress (repeatedBody e t) (fun s => ((s 2).num == 0) = true)
        (fun s => 1-(s 1).num) (fun _ => True) :=
  probe_refuses (x := Generic.Scalar.Bounded.inputs 1) (fuel := 2)
    (inv := fun s => (s 2).num == 0) (rank := fun s => 1-(s 1).num) (by decide +kernel)

end

section
open CallCertificates Generic.Recursion

theorem generic_recursive_certificate :
    CallCertificates.Executes recedeBIR recede.name 2 1 .contract ∧
    CallCertificates.Executes recedeMoveBIR recedeMove.name 2 1 .contract ∧
    CallCertificates.Executes bisectBIR bisect.name 3 6 .frozen ∧
    CallCertificates.Executes splitBIR CallCertificates.split.name 5 10 .frozen := by
  exact ⟨runs (budget := 128) (k := 1) (by decide +kernel),
    runs (budget := 128) (k := 1) (by decide +kernel),
    runs (budget := 128) (k := 3) (by decide +kernel),
    runs (budget := 128) (k := 4) (by decide +kernel)⟩

theorem generic_recursive_move :
    moveCases recedeMoveBIR (fun _ m => (layout m recedeMove.name).isSome) = true :=
  by decide +kernel

-- A zero decrement is a stationary activation. In contrast, decrement
-- by two at input two reaches a requires trap inside the callee.
theorem generic_recursive_rank (h : Generic.Checked m D) :
    Contract.validate recede (recedeBIR.set 691 0) 128 m = false ∧
    ∃ a, recover (recedeBIR.set 691 0) recede.name 128 = some a ∧
      ∀ rank post, ¬ Progress .contract a.body (fun n => 0 < n) rank post :=
  stationary_refused (by decide +kernel) h

theorem generic_recursive_blame (h : Generic.Checked m D) :
    Stopped (recedeBIR.set 691 2) recede.name 2 .contract (.trap 4 (some 14) (some 0)) ∧
    Contract.validate recede (recedeBIR.set 691 2) budget m = false := by
  have seen : Stopped (recedeBIR.set 691 2) recede.name 2 .contract (.trap 4 (some 14) (some 0)) :=
    observed_stop (steps := 23) (by decide +kernel)
  refine ⟨seen,?_⟩
  obtain ⟨_,_,dec,sig,_,_,stop⟩ := seen
  have repr : Generic.Scalar.Represents recede.params (Generic.Scalar.Bounded.inputs 2) := by
    have same : Generic.Scalar.Bounded.inputs 2 = Generic.Scalar.values [2] := by
      funext i; cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
    rw [same]
    exact Generic.Scalar.witness_represents rfl
  exact Contract.refuse_fault h dec sig repr stop (by nofun)

theorem generic_recursive_target :
    (Generic.V31.decodeModule (recedeBIR.set 724 1)).isNone = true ∧
    (recover (((bisectBIR.set 805 0).set 856 0).set 885 0) bisect.name 128).isNone = true ∧
    (recover (splitBIR.set 1155 2) CallCertificates.split.name 128).isNone = true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

-- Exercise the recursive branch at a positive input, beyond the
-- singleton interval used by the direct reference test.
theorem generic_call_order :
    callRows idHelperBIR 0 [1,0] [1,0] = true ∧
    CallCertificates.Executes idHelperBIR idHelper 3 0 .frozen ∧
    CallCertificates.Executes recedeChainBIR recedeChain.name 3 1 .contract ∧
    callRows topBIR 2 [4,3] [4,3] = true ∧
    Certificates.result topBIR (Certificates.nameBytes "oath_input:demo.top") [7] 128 .contract =
      some (.returned 7) ∧
    callRows reorderedBIR 0 [1,3,2] [1,2,3] = true ∧
    Certificates.result reorderedBIR (Certificates.nameBytes "oath_input:demo.reordered") [1] 128 .contract =
      some (.returned 1) := by
  exact ⟨by decide +kernel,runs (budget := 128) (k := 3) (by decide +kernel),
    runs (budget := 128) (k := 2) (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem generic_call_rows :
    splitRows splitBIR [2,1] true = true ∧ splitRows splitBIR [2,2] false = true ∧
    splitRows splitBIR [1] false = true ∧ splitRows splitBIR [1,2,0] false = true ∧
    splitRows splitBIR [1,0] false = true := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem generic_bool_helpers :
    callRows idBoolBIR 0 [0,1] [0,1] = true ∧
    CallCertificates.Executes idBoolBIR idBool 3 0 .frozen ∧
    Certificates.result readBoolBIR (Certificates.nameBytes "oath_input:demo.arg_bool_caller") [7] 128 .contract =
      some (.returned 7) ∧
    Certificates.result moveBoolBIR moveBool.name [1] 128 .contract = some (.returned 0) ∧
    Certificates.result moveBoolBIR moveBool.name [2] 128 .contract = some (.returned 2) := by
  exact ⟨by decide +kernel,runs (budget := 128) (k := 3) (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel⟩

-- Check the linked argument types and the symbolic binder separately.
-- Even a byte whose value fits in one bit has the wrong type.
theorem generic_argument_refusal (b : Generic.Scalar.Pred) (n : Generic.Scalar.Num) :
    wrongArguments idBoolBIR moveBoolBIR = true ∧
    Generic.Recursion.bind ⟨0,0,fun _ => some (.scalar (.bit b))⟩
      [⟨.reg 0,[],0,.leaf (.word 8)⟩] = none ∧
    Generic.Recursion.bind ⟨0,0,fun _ => some (.scalar (.num .u8 n))⟩
      [⟨.reg 0,[],0,.leaf (.word 1)⟩] = none :=
  ⟨by decide +kernel,rfl,rfl⟩

-- Use the right sibling twice, or project the first field instead of
-- the second. Both altered images still terminate and return a word.
theorem generic_recursive_sibling (h : Generic.Checked m D) :
    Bounded.validate bisect (bisectBIR.set 870 14) budget g m = false ∧
    Bounded.validate CallCertificates.split ((splitBIR.set 374 0).set 383 0) budget g m = false := by
  exact ⟨refuse (x := 3) (a := .word 8) Certificates.double_spec (by decide)
      (observed_stop (steps := 67) (by decide +kernel)) (by nofun) h,
    refuse (x := 5) (a := .word 5) Certificates.double_spec (by decide)
      (observed_stop (steps := 112) (by decide +kernel)) (by nofun) h⟩

theorem generic_recursive_faults (h : Generic.Checked m D) :
    Bounded.validate rise riseBIR budget g m = false ∧ Bounded.validate field fieldBIR budget g m = false :=
  ⟨refuse rise_spec (x := 2^63-1) (a := .trap 0 (some 8)) (by decide)
     (observed_stop (steps := 21) (by decide +kernel)) (by nofun) h,
   refuse field_spec (x := 5) (a := .word 2) (by decide)
     (observed_stop (steps := 28) (by decide +kernel)) (by nofun) h⟩

theorem generic_linked_helper (h : Generic.Checked m D) :
    Certificates.result relayBIR relay.name [1] 128 .contract = some (.returned 1) ∧
    Certificates.observed (relayBIR.set 438 24) relay.name [0] 14 .contract =
      some (.trap 4 (some 0) (some 1)) ∧
    relay.validate (relayBIR.set 438 24) budget m = false := by
  have bad : Certificates.observed (relayBIR.set 438 24) relay.name [0] 14 .contract =
      some (.trap 4 (some 0) (some 1)) := by decide +kernel
  obtain ⟨_,_,dec,sig,_,_,stop⟩ := Certificates.observed_stop bad
  exact ⟨by decide +kernel,bad,Generic.Scalar.Contract.refuse_fault h dec sig
    (Generic.Scalar.witness_represents rfl) stop (by nofun)⟩

theorem generic_restricted :
    Certificates.result remainingBIR Certificates.remaining.name [0,0] 128 .contract = some (.returned 60) ∧
    Certificates.result restrictedBIR restricted.name [0,0] 128 .contract = some .denied ∧
    Certificates.result restrictedBIR restricted.name [5,0] 128 .contract = some (.returned 55) :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
end

-- The overflowing sum lies outside the consumer domain. Its observed
-- trap alone cannot refute that claim. Instead, show that the missing
-- guard changes the required entry statement for *every* such graph.
section
open Generic Generic.Recursion

theorem refuse_entry {c : Scalar.Bounded} (link : Side.recover bytes c.name budget = some a)
    (diff : (a.roots c).entry ≠ bad)
    (fault : rootAt (Graph.statements g) (Graph.start g (g.length-1)) = some bad) :
    c.verify bytes g budget = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,sel,pass⟩ := (Option.any_eq_true ..).mp ok
  cases Option.some.inj (sel.symm.trans link)
  have roots := (Bool.and_eq_true_iff.mp pass).2
  have entry := (of_decide_eq_true (Bool.and_eq_true_iff.mp roots).2).2.2.2.2.1
  exact diff (Option.some.inj (entry.symm.trans fault))

def arithmeticLimit := 3
def returnLimit := arithmeticLimit+1
def branchLimit := 5
def readLimit := 2
def stepLimit := 19
def callLimit := 31
def cellLimit := 21
def cellSteps := 13
def nestLimit := 60

def sample (bytes name : List Nat) (x steps : Nat) := do
  let p ← V31.decodeModule bytes
  let l ← Side.signatureAt p name
  Counter.observe p l (Scalar.Bounded.inputs x) .frozen steps

def Trace (bytes name : List Nat) (x : Nat) (o : Outcome) :=
  ∃ p l, V31.decodeModule bytes = some p ∧ Side.signatureAt p name = some l ∧
    Counter.Observed p l (Scalar.Bounded.inputs x) .frozen o

theorem observation (e : sample bytes name x steps = some z) : Trace bytes name x z := by
  obtain ⟨p,h,r⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨l,sig,run⟩ := Option.bind_eq_some_iff.mp r
  exact ⟨p,l,h,sig,Counter.observed run⟩

open Certificates in
theorem guard_refused :
    Trace doubleBIR double.name (2^62) (.trap .overflow (some 0)) ∧
    ∃ a b, Side.recover doubleBIR double.name 256 = some a ∧ omitGuard a = some b ∧
      (a.roots double).entry ≠ (b.roots double).entry ∧
      ∀ g, rootAt (Graph.statements g) (Graph.start g (g.length-1)) = some (b.roots double).entry →
        double.verify doubleBIR g = false := by
  have different : (Side.recover doubleBIR double.name 256).any (fun a =>
      (omitGuard a).any fun b => decide ((a.roots double).entry ≠ (b.roots double).entry)) = true :=
    by decide +kernel
  obtain ⟨a,link,hit⟩ := (Option.any_eq_true ..).mp different
  obtain ⟨b,alter,ne⟩ := (Option.any_eq_true ..).mp hit
  exact ⟨observation (steps := arithmeticLimit) (by decide +kernel),a,b,link,alter,of_decide_eq_true ne,
    fun _ => refuse_entry link (of_decide_eq_true ne)⟩

open Certificates in
theorem branch_refused :
    (∃ p l, V31.decodeModule branchBIR = some p ∧ Scalar.layout p midpoint.name = some l ∧
      Execution p.image.code (Scalar.start l (Scalar.values [0,1]) .contract) .denied) ∧
    ∀ m ps budget, ModuleDerivable m ps →
      midpoint.validate branchBIR budget m = false := by
  have seen : Certificates.observed branchBIR midpoint.name [0,1] branchLimit .contract = some .denied :=
    by decide +kernel
  refine ⟨?_,?_⟩
  · obtain ⟨p,l,h,sig,_,_,stop⟩ := Certificates.observed_stop seen
    have run : (V31.decodeModule branchBIR).bind (fun p => (Scalar.layout p midpoint.name).bind fun l =>
        Counter.observe p l (Scalar.values [0,1]) .contract branchLimit) = some .denied := by decide +kernel
    rw [h,Option.bind_some,sig,Option.bind_some] at run
    obtain ⟨_,fin,_⟩ := Counter.observed run
    have eq := fin.unique stop
    rw [← eq] at fin
    exact ⟨p,l,h,sig,fin⟩
  · intro _ _ _ ok
    obtain ⟨_,E,d⟩ := ok
    exact wrong_branch seen (checked_interface d)

private theorem square_interprets :
    squareClaim.Interprets (fun n => decide (n < 2^63)) (fun n => n*n) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.bound l.supported (n := n) (.refl _) .i64),
    (Conv.root .beta).trans (l.product (.refl _) (.refl _))⟩

private theorem zero_interprets :
    zeroClaim.Interprets (fun n => decide (n = 1)) (fun _ => 0) := by
  intro D l n
  exact ⟨(Conv.root .beta).trans (l.base.same (.refl _) (.refl _)),.root .beta⟩

def Disagrees (c : Scalar.Bounded) (bytes : List Nat) (x : Nat) (o : Outcome) :=
  Trace bytes c.name x o ∧ ∀ g budget, GraphDerivable g → c.verify bytes g budget = false

theorem mismatch {c : Scalar.Bounded} {value : Nat → Nat} (spec : c.Interprets dom value)
    (inside : dom x = true) (wrong : o ≠ Outcome.normal (value x)) (steps : Nat)
    (e : sample bytes c.name x steps = some o) : Disagrees c bytes x o := by
  obtain ⟨p,l,h,sig,seen⟩ := observation e
  refine ⟨⟨p,l,h,sig,seen⟩,?_⟩
  intro g b ok
  obtain ⟨_,_,E,_,d⟩ := ok
  exact c.refuse_observation spec inside h sig seen wrong (g := g) (budget := b) (checked_interface d)

theorem mul_refused : Disagrees squareClaim squareBIR (2^32) (.trap .overflow (some 0)) :=
  mismatch square_interprets (by decide) (by decide) arithmeticLimit (by decide +kernel)

theorem back_refused : Disagrees zeroClaim repeatedBIR 1 (.normal 2) :=
  mismatch zero_interprets (by decide) (by decide) callLimit (by decide +kernel)

open CallCertificates in
theorem rise_refused :
    Stopped riseBIR rise.name (2^63-1) .frozen (.trap 0 (some 8)) ∧
    ∀ g budget, GraphDerivable g → validateRecursive rise riseBIR budget g = false := by
  refine ⟨observed_stop (steps := 21) (by decide +kernel),?_⟩
  intro g budget ok
  obtain ⟨_,_,E,_,d⟩ := ok
  exact (generic_recursive_faults (checked_interface d)).1

open CallCertificates in
theorem field_refused :
    Stopped fieldBIR field.name 5 .frozen (.word 2) ∧
    ∀ g budget, GraphDerivable g → validateRecursive field fieldBIR budget g = false := by
  refine ⟨observed_stop (steps := 28) (by decide +kernel),?_⟩
  intro g budget ok
  obtain ⟨_,_,E,_,d⟩ := ok
  exact (generic_recursive_faults (checked_interface d)).2

-- A singleton domain makes every mutation falsifiable by one machine
-- run. Five faults share the same decoded array program.
theorem point_mismatch (steps : Nat) (wrong : o ≠ Outcome.normal answer)
    (e : sample bytes (pointClaim name x answer).name x steps = some o) :
    Disagrees (pointClaim name x answer) bytes x o :=
  mismatch (LoopCertificates.point_spec _ _ _) (by simp) wrong steps e

end

theorem rem_refused : Disagrees (pointClaim "cells" 0 1) cellsBIR 0 (.trap .divisionByZero (some 8)) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem store_refused : Disagrees (pointClaim "cells" 4 0) cellsBIR 4 (.trap .bounds (some 4)) :=
  point_mismatch cellSteps (by decide) (by decide +kernel)

theorem load_refused : Disagrees (pointClaim "cells" 2 0) cellsBIR 2 (.trap .bounds (some 13)) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem index_refused : Disagrees (pointClaim "cells" 1 1) cellsBIR 1 (.normal 0) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem stale_refused : Disagrees (pointClaim "cells" 3 0) cellsBIR 3 (.normal 1) :=
  point_mismatch cellLimit (by decide) (by decide +kernel)

theorem nest_refused : Disagrees (pointClaim "nest" 1 0) nestBIR 1 (.normal 1) :=
  point_mismatch nestLimit (by decide) (by decide +kernel)

-- A well-typed Boolean theorem can have either witness. Merely exporting
-- a transparent alias does not make the observation determined. Check even
-- dead globals in the type and body, as well as a proposed incomplete mask.
def flag : Declaration := ⟨"flag",[.con .bool],none⟩
def aliasDecl : Declaration := ⟨"seen",[.con .bool],some [.glob 0]⟩
def transparent : Oath.Module := [{flag with definition := some [.con .yes]},aliasDecl]

theorem support_refused :
    let roles : Public.Roles := [(1,B)]
    Public.ready transparent roles = true ∧
    Public.ready [flag,aliasDecl] roles = false ∧
    Public.ready [flag,{aliasDecl with statement := [.glob 0,.con .bool],definition := some [.con .yes]}]
      roles = false ∧
    Public.ready [flag,{aliasDecl with definition := some [.glob 0,.con .yes]}] roles = false ∧
    Public.accepts transparent #[false,true] roles = false ∧
    Public.ready transparent [(1,N)] = false ∧
    Public.ready transparent [(2,B)] = false := by decide +kernel

-- A well-formed edit alone is insufficient. Neither the original trap
-- nor the resulting gap is authorized by a proof for a smaller domain.
def host := "x86_64-unknown-linux-gnu".toUTF8.data.toList.map UInt8.toNat
def cellEdit := Multisite.store
def nestEdit : Generic.Batch.Request :=
  ⟨⟨0,7,3⟩,0,.store 1 12 13 ⟨8,.owned 2⟩,some 20,[⟨883,884,.bounds⟩]⟩
def readEdit : Generic.Batch.Request :=
  ⟨⟨0,0,1⟩,0,.load 1 0 0 ⟨32,.slice none⟩,some 1,[⟨240,241,.ownership⟩,⟨250,251,.bounds⟩]⟩
def readDst := (readBIR.set 240 1).set 250 1
def lateSteps := 55

open Generic.Batch in
theorem edit_refused :
    let b := cellsBIR.set 473 1
    validate [cellEdit] cellsBIR b = true ∧
    validate [cellEdit] cellsBIR cellsBIR = false ∧
    validate [{cellEdit with site := ⟨1,1,7⟩}] cellsBIR b = false ∧
    validate [{cellEdit with site := ⟨0,1,6⟩}] cellsBIR b = false ∧
    validate [{cellEdit with check := .store 1 6 8 Multisite.bytes2}] cellsBIR b = false ∧
    validate [{cellEdit with origin := some 5}] cellsBIR b = false ∧
    validate [cellEdit] cellsBIR (b.set 6 121) = false ∧
    validate [cellEdit] cellsBIR (b.set 30 2) = false ∧
    Generic.Batch.validate [cellEdit] cellsBIR ((b.set 377 2).set 378 1) = false ∧
    Generic.Batch.validate [cellEdit] cellsBIR (b.set 438 31) = false ∧
    Generic.Batch.validate [cellEdit] cellsBIR (b.set 380 145) = false ∧
    Generic.Batch.validate [cellEdit] cellsBIR (b ++ [0]) = false := by decide +kernel

theorem projection_refused :
    Generic.Batch.validate [readEdit] readBIR readDst = true ∧
    Generic.Batch.validate [readEdit] readBIR (readBIR.set 240 1) = false ∧
    Generic.Batch.validate [readEdit] readBIR (readBIR.set 250 1) = false ∧
    Generic.Batch.validate [readEdit] readBIR (readDst.set 242 2) = false ∧
    Generic.Batch.validate [readEdit] readBIR readDst.dropLast = false ∧
    Generic.Batch.validate [{readEdit with frame := 1}] readBIR readDst = false := by decide +kernel

section
open Checks.Multisite

theorem batch_slot_ownership :
    Generic.V31.slotOwn.run [0] = some (⟨0,none⟩,[]) ∧
    Generic.V31.slotOwn.run [1,7] = some (⟨1,some 7⟩,[]) ∧
    Generic.V31.slotOwn.run [1] = none ∧
    Generic.V31.slotOwn.run [2] = some (⟨2,none⟩,[]) ∧
    Generic.V31.slotOwn.run [3] = none ∧
    Generic.V31.regOwn.run [3] = some (⟨3,none⟩,[]) ∧
    (Generic.V31.decodeModule ((doubleBIR.set 180 3).set 249 3)).isNone := by decide +kernel

theorem batch_stale_wire :
    (Generic.V31.decodeModule (doubleBIR.set 4 32)).isNone ∧
    (Generic.V31.decodeModule (readBIR.set 4 32)).isNone ∧
    Generic.Batch.validate batch (cellsBIR.set 4 32) ((edit cellsBIR).set 4 32) = false := by
  decide +kernel

theorem batch_envelopes :
    (Generic.V31.decodeModule doubleBIR).any (fun m => m.abi == .report && m.frames.length == 1) ∧
    (Generic.V31.decodeModule readBIR).any (fun m => m.abi == .library && m.library.isSome) ∧
    (Generic.V31.decode (doubleBIR.set 33 1)).isNone ∧
    (Generic.V31.decode (readBIR.set 120 206)).isNone := by decide +kernel

theorem batch_valid :
    Generic.Batch.validate batch cellsBIR (edit cellsBIR) = true := by decide +kernel

theorem batch_hidden :
    let dst := edit cellsBIR
    Generic.V31.decode (hidden dst) = Generic.V31.decode dst ∧
    Generic.Batch.validate batch cellsBIR (hidden dst) = false := by decide +kernel

theorem batch_wrong_site :
    Generic.Batch.validate wrongSite cellsBIR (edit cellsBIR) = false := by decide +kernel

theorem batch_spans :
    let dst := edit cellsBIR
    Generic.Batch.validate wrongRole cellsBIR dst = false ∧
    Generic.Batch.validate wrongEnd cellsBIR dst = false ∧
    Generic.Batch.validate batch cellsBIR (dst.set 540 0) = false ∧
    Generic.Batch.validate (Multisite.load::batch) cellsBIR dst = false := by decide +kernel

theorem batch_mirror :
    let dup := {Multisite.load with fields := Multisite.load.fields ++ Multisite.load.fields}
    Generic.Batch.validate [dup] cellsBIR ((cellsBIR.set 540 1).set 550 1) = false ∧
    Generic.Batch.validate [remainder,store] cellsBIR (edit cellsBIR) = false ∧
    Generic.Batch.validate batch (hidden cellsBIR) (edit cellsBIR) = false := by decide +kernel

end

section
open Generic hiding owner
set_option backward.match.sparseCases false

-- Checks/safety.blood: demo.helper calls demo.bump. Restore checked tags
-- for the division and addition and select checked rows in the v2 plan.
def linkedDst := fixture% "helper"
def linkedSrc := (linkedDst.set 282 3).set 455 0
def localDst := linkedSrc.set 282 30
def helperName := [111,97,116,104,95,105,110,112,117,116,58,100,101,109,111,46,104,101,108,112,101,114]
def helperPlan : Safety.Plans := ⟨[
  2,1,5,0,8,0,0,0,8,0,0,0,64,0,0,0,64,0,0,0,64,0,0,0,1,5,1,0,255,1,
  0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,1,0,255,1,1,0,255,255,255,255,255,255,255,255,255,
  1,1,2,2,1,0,255,255,255,255,255,255,255,255,127,1,0,3],none⟩

def quotient : Batch.Request :=
  ⟨⟨0,0,3⟩,0,.arithmetic 3 ⟨64,false⟩ .div 1 2,some 0,[⟨282,283,.arithmetic⟩]⟩
def increment : Batch.Request :=
  ⟨⟨1,0,3⟩,1,.arithmetic 3 ⟨64,false⟩ .add 1 2,some 0,[⟨455,456,.arithmetic⟩]⟩

def arg : Generic.Values := fun | .slot 0 => some (.word 5) | _ => none
def invocation (id : Nat) : Config := (.run ⟨id,⟨0,0,arg⟩,[]⟩,Multisite.context)

theorem batch_link :
    Safety.authorize helperName linkedSrc localDst helperPlan [quotient] ∧
    Batch.validate [quotient,increment] linkedSrc linkedDst ∧
    Batch.validate [quotient] linkedSrc linkedDst = false ∧
    Batch.validate [quotient,increment] localDst linkedDst = false := by decide +kernel

theorem batch_shared (read : V31.decode linkedSrc = some p) :
    Scalar.Total p.code (invocation 1) ∧ Batch.Stable p.code (invocation 1) ∧
    Multisite.Visited p.code (invocation 1) increment true ∧
    Multisite.Visited p.code (invocation 0) increment true ∧
    Multisite.Visited p.code (invocation 0) quotient true := by
  have control : (V31.decode linkedSrc).any (fun a =>
      (a.code.all fun row => !row.2.action.floating) &&
      decide (Immutable.runSteps a.code 5 (invocation 1) = some (.normal 6) ∧
        Multisite.observe a.code (invocation 1) 3 increment = some (increment.site,true) ∧
        Multisite.observe a.code (invocation 0) 5 increment = some (increment.site,true) ∧
        Multisite.observe a.code (invocation 0) 8 quotient = some (quotient.site,true))) := by decide +kernel
  rw [read,Option.any_some] at control
  obtain ⟨plain,tests⟩ := Bool.and_eq_true_iff.mp control
  obtain ⟨answer,direct,nested,after⟩ := of_decide_eq_true tests
  obtain ⟨e,done,eq⟩ := Immutable.observe_sound answer
  rw [Immutable.normal_outcome eq] at done
  exact ⟨⟨_,done,True.intro⟩,Batch.ordinary plain,
    Multisite.visit direct,Multisite.visit nested,Multisite.visit after⟩

theorem batch_project :
    ∃ p q, V31.decode linkedSrc = some p ∧ V31.decode linkedDst = some q ∧
      Batch.Exact p [quotient,increment] linkedSrc linkedDst ∧
      EquivalentWide p.code q.code (invocation 0) ∧ EquivalentWide p.code q.code (invocation 1) := by
  have closed (p) (read : V31.decode linkedSrc = some p) (e) (root : e = invocation 1) :
      Scalar.Total p.code e ∧ Batch.Stable p.code e := by
    subst e
    exact ⟨(batch_shared read).1,(batch_shared read).2.1⟩
  obtain ⟨m,f,q,b,hq,bytes,_,eq⟩ := Batch.project (rs := [increment]) (roots := (· = invocation 1))
    batch_link.1 batch_link.2.1 closed
  have shape : ((V31.decodeModule linkedSrc).bind Safety.recover).any (fun g =>
      decide (g.entry = 0 ∧ g.params = [(.slot 0,⟨⟨8,false⟩,none,none⟩)] ∧ g.needs 0 = [])) := by
    decide +kernel
  rw [b.original,Option.bind_some,b.frame,Option.any_some] at shape
  obtain ⟨id,params,needs⟩ := of_decide_eq_true shape
  have typed : Batch.Inputs f (invocation 0) := by
    refine ⟨arg,Multisite.context,⟨?_,?_⟩,by simp only [invocation,Safety.FrameCode.initialState,id]⟩
    · intro x t mem
      rw [params,List.mem_singleton] at mem
      cases mem
      exact ⟨fun ty h => by cases h; exact ⟨5,rfl,by decide⟩,fun k h => nomatch h⟩
    · intro x t mem
      rw [needs] at mem
      contradiction
  exact ⟨m.image,q,b.subject.1,hq,bytes,(eq _ (.inr typed)).2,(eq _ (.inl rfl)).2⟩

open Opt.Release ReleaseCases

def releaseRows := [quotient,increment]
def releases := images linkedSrc linkedDst

theorem batch_release_links :
    Batch.offsets releaseRows = [282,455] ∧
    (∀ t, verify roster Platform.linux.name t releaseRows linkedSrc linkedDst
      (releases t).1 (releases t).2) ∧
    (V31.decode (releases .web).1).any (fun b =>
      decide (Batch.offsets (releaseRows.map (relocate b)) = [283,461])) ∧
    (V31.decode (releases .linux).1).any (fun b =>
      decide (Batch.offsets (releaseRows.map (relocate b)) = [287,465])) := by
  exact ⟨rfl,fun t => by cases t <;> decide +kernel,by decide +kernel,by decide +kernel⟩

-- Discharge the guard premise for *all* u8 inputs to the exported caller
-- and both modes, including the addition inside the unexported leaf.
theorem batch_release_covered (t : Platform) (allow : Policy) (read : V31.decode linkedSrc = some p) :
    Coverage (whole t) allow roster.exports releaseRows p.code := by
  obtain ⟨m,f,b,flow,_⟩ := Batch.flow (rs := [increment]) batch_link.1 batch_link.2.1
  cases Option.some.inj (read.symm.trans b.subject.1)
  have shape : ((V31.decodeModule linkedSrc).bind Safety.recover).any (fun g =>
      decide (g.entry = 0 ∧ g.params = [(.slot 0,⟨⟨8,false⟩,none,none⟩)] ∧ g.needs 0 = [])) := by
    decide +kernel
  rw [b.original,Option.bind_some,b.frame,Option.any_some] at shape
  obtain ⟨id,params,needs⟩ := of_decide_eq_true shape
  refine ⟨?_,fun _ _ _ _ outside => nomatch outside⟩
  rintro _ ⟨e,mem,args,valid,mode,rfl⟩
  cases List.mem_singleton.mp mem
  obtain ⟨x,rfl,small⟩ := Export.single (e := owner) rfl valid
  apply flow
  let slots : Generic.Values := fun
    | .reg _ => none
    | .slot i => ([(0,Arg.word x)].lookup i).map Arg.datum
  refine ⟨slots,{memory := .empty,mode},⟨?_,?_⟩,?_⟩
  · intro j ty h
    rw [params,List.mem_singleton] at h
    cases h
    exact ⟨fun _ h => by cases h; exact ⟨x,rfl,small⟩,fun _ h => nomatch h⟩
  · intro j info h
    rw [needs] at h
    contradiction
  · rw [Safety.FrameCode.initialState,id]; rfl

-- Bind the four independently measured SHA-256 values. A swapped
-- candidate digest is rejected even with the platform tag unchanged.
theorem batch_release_wide (hash : Measure)
    (measured : ∀ t, measure hash t (releases t).1 (releases t).2 = pins t) :
    paired hash pins roster Platform.linux.name releaseRows linkedSrc linkedDst releases ∧
    Opt.Release.check hash {(pins .web) with candidate := (pins .linux).candidate}
      roster Platform.linux.name .web releaseRows linkedSrc linkedDst
      (releases .web).1 (releases .web).2 = false ∧
    ∀ t allow, Uses t allow → ∃ a b c d,
      Correspondence (whole t) allow roster releaseRows Platform.linux.name linkedSrc linkedDst
        (releases t).1 (releases t).2 a b c d := by
  have ok : paired hash pins roster Platform.linux.name releaseRows linkedSrc linkedDst releases := by
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,List.all_eq_true.mpr ?_⟩
    intro t _
    apply decide_eq_true
    have valid : (pins t).valid := by cases t <;> decide +kernel
    simp only [replay,measured t,batch_release_links.2.1 t,valid,Bool.and_self,ite_true]
  obtain ⟨_,different,pass⟩ := paired_checked ok
  refine ⟨ok,wrong_digest (.inr ?_),?_⟩
  · exact fun same => different ((congrArg Receipt.candidate (measured .web)).symm.trans same)
  · intro t allow policy
    exact (batch_sound (domain := whole t) policy (pass t)
      (fun _ read _ => batch_release_covered t allow read)).2.2

theorem batch_release_refused :
    let tryMap := fun map => verify map Platform.linux.name .web releaseRows linkedSrc linkedDst
      (releases .web).1 (releases .web).2
    let redirect := fun bytes => library .web bytes [98,117,109,112]
    tryMap {roster with callers := []} = false ∧
    tryMap {roster with owners := [0]} = false ∧
    (V31.decode (redirect linkedSrc)).isSome ∧
    verify roster Platform.linux.name .web releaseRows linkedSrc linkedDst
      (redirect linkedSrc) (redirect linkedDst) = false ∧
    verify roster Platform.linux.name .linux releaseRows linkedSrc linkedDst
      (releases .web).1 (releases .web).2 = false ∧
    Batch.validate releaseRows (releases .web).1 (releases .web).2 = false := by decide +kernel

-- Each change is an exact simultaneous edit in isolation. Even the
-- execution images agree across the pool mutation.
theorem batch_release_pool :
    let src := withPool linkedSrc 147 7
    let dst := withPool linkedDst 147 7
    let before := withPool (releases .web).1 148 8
    let after := withPool (releases .web).2 148 8
    let rows := [{quotient with fields := [⟨285,286,.arithmetic⟩]},
                 {increment with fields := [⟨458,459,.arithmetic⟩]}]
    Batch.validate rows src dst ∧
    (V31.decode before).any (fun b => Batch.validate (rows.map (relocate b)) before after) ∧
    V31.decode before = V31.decode (withPool (releases .web).1 148 7) ∧
    verify roster Platform.linux.name .web rows src dst
      (withPool (releases .web).1 148 7) (withPool (releases .web).2 148 7) ∧
    verify roster Platform.linux.name .web rows src dst before after = false := by decide +kernel

theorem batch_release_extent :
    Platform.web.extent 0 0 ∧ Platform.web.extent 4 536870911 ∧
    Platform.web.extent 4 536870912 = false ∧ Platform.web.extent (2^32-4) 1 = false ∧
    Platform.web.extent 0 1 = false ∧ Platform.web.extent 4 (2^32) = false ∧
    lowWord (2^32) = 0 ∧ Platform.linux.extent 4 (2^32) ∧
    Platform.linux.extent 0 1 = false ∧ Platform.linux.extent 4 (2^48) = false ∧
    Platform.linux.extent (2^64-4) 1 = false := by decide +kernel

def positiveDomain (arch : Platform) : Domain :=
  ⟨arch,fun _ args => match args with | [.word x] => decide (1 ≤ x) | _ => false⟩

-- Zero is an ABI-valid start outside 1..255. Observe the actual denial
-- and its exact frozen origin, and cover the prefix in both modes.
theorem batch_release_denied (arch : Platform) (allow : Policy) :
    (positiveDomain arch).starts [owner] (owner.start [.word 0] .contract) ∧
    ∃ m, V31.decodeModule scalarMoveBIR = some m ∧ exportAt m (0,demo) = some owner ∧
      (positiveDomain arch).denies [owner] m.image.code allow := by
  have ok : (V31.decodeModule scalarMoveBIR).any (fun m =>
      (m.image.code.all fun row => !row.2.action.floating) &&
      decide (exportAt m (0,demo) = some owner ∧
        Immutable.runSteps m.image.code 5 (owner.start [.word 0] .contract) = some .denied ∧
        Scalars.run m.image.code (owner.start [.word 0] .contract) 5 = some .denied ∧
        Immutable.runSteps m.image.code 5 (owner.start [.word 0] .frozen) = some (.trap .requiresClause (some 0)) ∧
        Scalars.run m.image.code (owner.start [.word 0] .frozen) 5 = some (.trap 4 (some 0)))) := by
    decide +kernel
  obtain ⟨m,read,h⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨plain,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sig,contract,denial,frozen,origin⟩ := of_decide_eq_true h
  refine ⟨⟨owner,.head _,[.word 0],rfl,.contract,rfl⟩,m,read,sig,?_⟩
  intro e mem args valid outside
  cases List.mem_singleton.mp mem
  obtain ⟨x,rfl,_⟩ := Export.single (e := owner) rfl valid
  cases x with
  | succ x => exact False.elim (of_decide_eq_false outside (Nat.succ_pos x))
  | zero =>
    refine ⟨some 0,?_⟩
    intro mode
    apply Rejects.ordinary _ plain
    cases mode with
    | contract =>
      obtain ⟨_,run,_⟩ := Immutable.observe_sound contract
      obtain ⟨_,_,stop⟩ := Scalars.reached denial
      rw [← run.unique stop] at run
      exact run
    | frozen =>
      obtain ⟨_,run,_⟩ := Immutable.observe_sound frozen
      obtain ⟨_,_,stop⟩ := Scalars.reached origin
      rw [← run.unique stop] at run
      exact run

end

theorem cell_gap :
    Disagrees (pointClaim "cells" 4 0) cellsBIR 4 (.trap .bounds (some 4)) ∧
    Disagrees (pointClaim "cells" 4 0) (cellsBIR.set 473 1) 4 (.proofGap (some 4)) :=
  ⟨store_refused,point_mismatch cellSteps (by decide) (by decide +kernel)⟩

-- Count completed stores at the very same PC. The two successful
-- iterations cannot justify the third one. Charge each trace just once.
section
open Generic Generic.Recursion

set_option backward.match.sparseCases false in
def visits (p : Code) : Nat → Config → Nat → Option (Nat × Outcome)
  | _,(.stop _ e,_),n => (Immutable.outcome e).map (n,·)
  | 0,(.run _,_),_ => none
  | k+1,(.run s,w),n =>
    match (dispatch p (.run s,w) : Packets.Op (.run s)) with
    | .tick c m => visits p k (c,{w with memory := m})
        (if point s == nestEdit.site && (c matches .run _) then n+1 else n)
    | _ => none

theorem visits_run (h : visits p k s n = some (count,o)) :
    Immutable.runSteps p k s = some o := by
  induction k generalizing n s with
  | zero =>
    obtain ⟨ctl,w⟩ := s
    cases ctl with
    | run => contradiction
    | stop _ e => rw [visits] at h; cases eq : Immutable.outcome e <;> rw [eq] at h <;> cases h; exact eq
  | succ k ih =>
    obtain ⟨ctl,w⟩ := s
    cases ctl with
    | stop _ e => rw [visits] at h; cases eq : Immutable.outcome e <;> rw [eq] at h <;> cases h; exact eq
    | run t =>
      rw [visits] at h
      rw [Immutable.runSteps]
      cases eq : (dispatch p (.run t,w) : Packets.Op (.run t)) <;> rw [eq] at h
      · exact ih h
      all_goals contradiction

def late (b : List Nat) := do
  let p ← V31.decodeModule b
  let l ← Side.signatureAt p nestName
  visits p.image.code lateSteps (Scalar.start l (Scalar.Bounded.inputs 3) .frozen) 0

theorem late_run (h : late b = some (2,o)) :
    sample b nestName 3 lateSteps = some o := by
  obtain ⟨p,dec,moves⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,sig,seen⟩ := Option.bind_eq_some_iff.mp moves
  exact Option.bind_eq_some_iff.mpr ⟨p,dec,Option.bind_eq_some_iff.mpr ⟨l,sig,visits_run seen⟩⟩


theorem late_gap :
    let dst := nestBIR.set 883 1
    Batch.validate [nestEdit] nestBIR dst = true ∧
    late nestBIR = some (2,.trap .bounds (some 20)) ∧
    late dst = some (2,.proofGap (some 20)) ∧
    Disagrees (pointClaim "nest" 3 1) nestBIR 3 (.trap .bounds (some 20)) ∧
    Disagrees (pointClaim "nest" 3 1) dst 3 (.proofGap (some 20)) := by
  have a : late nestBIR = some (2,.trap .bounds (some 20)) := by decide +kernel
  have b : late (nestBIR.set 883 1) = some (2,.proofGap (some 20)) := by decide +kernel
  exact ⟨by decide +kernel,a,b,point_mismatch lateSteps (by decide) (late_run a),
    point_mismatch lateSteps (by decide) (late_run b)⟩

theorem export_uncovered :
    ¬ ∀ x : Nat, x < 2^63 → decide (x ≤ 10000000) = true :=
  fun h => Bool.false_ne_true (h 10000001 (by decide))

private def widthCoverage (t : Ty) :=
  let check := fun d p => Prefix.accepts d t p
  let branch := fun n term => Prefix.branch (.high n) .other term
  check ⟨0,9⟩ (branch 9 .denied) && !check ⟨0,9⟩ .other &&
    check ⟨0,2^t.width-1⟩ .other && !check ⟨1,2^t.width-1⟩ .other &&
    !check ⟨0,2^t.width-2⟩ .other && !check ⟨0,9⟩ (branch 10 .denied) &&
    !check ⟨0,9⟩ (branch 9 .other) && !check ⟨0,9⟩ (branch 9 (.branch .other .other .denied))

theorem scalar_uncovered :
    [.u8,.u16,.u32,.u64].all widthCoverage = true ∧
    Prefix.accepts ⟨0,2^64-1⟩ .i64 .other = false ∧
    Prefix.accepts ⟨0,2^64-1⟩ .u64 .other = true := by decide +kernel

-- Transport the actual denial through every edit, including visits
-- before the rejecting branch. The entry and domain are arbitrary.
theorem entry_traps {a : Side} (link : Side.Linked p name budget a)
    (covers : Prefix.accepts d ty a.prefixOf = true)
    (word : x < 2^ty.bits) (outside : d.inside x = false)
    (small : Scalar.InBounds (a.signature.params.map Prod.snd) (Scalar.Bounded.inputs x))
    (sites : List Site) :
    let i := Scalar.start a.signature (Scalar.Bounded.inputs x) .contract
    Execution p.image.code i .denied ∧ Execution (rewrite p.image.code sites) i .denied ∧
      Equivalent p.image.code (rewrite p.image.code sites) i := by
  have run := Side.denies link small (Prefix.outside covers word outside)
  have eq := simultaneous (run.prefix_safe (.inr rfl) sites)
  exact ⟨run,run.transport eq.packets,eq⟩

end

-- Give the small read fixture a single export "r" in both string and
-- function tables. The longer frame shifts the candidate's two fields.
-- No different guard, fallback, dispatch or ABI has this correspondence.
def exportRead (b : List Nat) :=
  let header := (b.take 36 ++ [2,1,114] ++ (b.drop 37).take 83)
  header ++ [207,1] ++ (b.drop 122).take 169 ++ [1,1,114] ++ b.drop 292

def releaseRead (before after : List Nat) :=
  (Generic.V31.decodeModule readBIR).any fun p =>
    (Opt.Release.inventory p [(0,[114])]).any fun roster =>
      Opt.Release.verify roster host .linux [readEdit] readBIR readDst before after

theorem release_refused :
    let before := exportRead readBIR
    let after := exportRead readDst
    releaseRead before after = true ∧
    releaseRead (before.set 30 1) after = false ∧
    releaseRead (before.set 295 115) after = false ∧
    releaseRead before (after.set 360 1) = false ∧
    ∀ other, other ≠ after → releaseRead before other = false := by
  have ok : releaseRead (exportRead readBIR) (exportRead readDst) = true := by decide +kernel
  refine ⟨ok,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro other diff
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,dec,ok⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨_,row,ok⟩ := (Option.any_eq_true ..).mp ok
  rw [releaseRead,dec,Option.any_some,row,Option.any_some] at valid
  exact diff (Opt.Release.exact_link valid ok)

section
open Checks.WordCases Generic Generic.Recursion
set_option backward.match.sparseCases false

-- Each witness rules out every proposed graph and reconstruction budget
-- on any encoding with the same decoded module. The machine is observed
-- independently of the certificate and the faulty mathematical answer.
def WordRefusal (c : Case) (wire : List Nat) :=
  c.actual ≠ .normal c.wrong ∧ Disagrees c.claim wire c.x c.actual ∧
  (∀ bytes, V31.decodeModule bytes = V31.decodeModule wire → Disagrees c.claim bytes c.x c.actual) ∧
  ∃ a b, Side.recover wire c.claim.name 256 = some a ∧ c.alter a = some b ∧
    a.frozen.run (Scalar.Bounded.inputs c.x) 0 = c.answer ∧
    b.frozen.run (Scalar.Bounded.inputs c.x) 0 = .returned c.wrong ∧
    (a.roots c.claim).entry ≠ (b.roots c.claim).entry ∧
    ∀ bytes g, V31.decodeModule bytes = V31.decodeModule wire →
      rootAt (Graph.statements g) (Graph.start g (g.length-1)) = some (b.roots c.claim).entry →
      c.claim.verify bytes g = false

theorem word_refusal {c : Case}
    (wrong : c.actual ≠ .normal c.wrong)
    (run : sample wire c.claim.name c.x c.steps = some c.actual) (paths : c.symbolic wire = true) :
    WordRefusal c wire := by
  obtain ⟨a,link,paths⟩ := (Option.any_eq_true ..).mp paths
  obtain ⟨b,alter,seen⟩ := (Option.any_eq_true ..).mp paths
  obtain ⟨real,bad,ne⟩ := of_decide_eq_true seen
  refine ⟨wrong,point_mismatch c.steps wrong run,?_,a,b,link,alter,real,bad,ne,?_⟩
  · intro bytes eq
    apply point_mismatch c.steps wrong
    rw [sample,eq]
    exact run
  · intro bytes g eq
    exact refuse_entry (by rw [Side.recover,eq]; exact link) ne

theorem width_refused : WordRefusal width (fixture% "words/clip") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)
theorem mask_refused : WordRefusal mask (fixture% "words/left") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)
theorem arithmetic_refused : WordRefusal arithmetic (fixture% "words/right") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)
theorem checked_refused : WordRefusal checked (fixture% "words/count") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)
theorem inferred_refused : WordRefusal inferred (fixture% "words/inferred") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)
theorem andOr_refused : WordRefusal andOr (fixture% "words/parity") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)
theorem neighbor_refused : WordRefusal neighbor (fixture% "words/paint") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)
theorem proved_refused : WordRefusal proved (fixture% "words/proved") :=
  word_refusal (by decide) (by decide +kernel) (by decide +kernel)

private theorem directAt {c : Reference.Request} {first second : List Nat} (ok : GraphDerivable g)
    (valid : validateRecursiveReference c first second budget g = true)
    (inside : c.interval.inside x = true) :
    ∃ p q l r, V31.decodeModule first = some p ∧ V31.decodeModule second = some q ∧
      Side.signatureAt p c.reference = some l ∧ Side.signatureAt q c.implementation = some r ∧
      Direct.Agree p q l r x := by
  obtain ⟨_,_,E,_,d⟩ := ok
  obtain ⟨a,da,good⟩ := (Option.any_eq_true ..).mp valid
  obtain ⟨b,db,good⟩ := (Option.any_eq_true ..).mp good
  obtain ⟨p,dp,la⟩ := Option.bind_eq_some_iff.mp da
  obtain ⟨q,dq,lb⟩ := Option.bind_eq_some_iff.mp db
  have h := Direct.accepted c (checked_interface d) (Side.selected la) (Side.selected lb) good
  exact ⟨p,q,_,_,dp,dq,Side.selected_signature la,Side.selected_signature lb,(h.point x inside).2⟩

private theorem named {p : V31.Module} (sig : Side.signatureAt p name = some l) :
    p.names.filter (fun n => n.1 == p.entry) = [(p.entry,name)] := by
  apply Decidable.byContradiction
  intro bad
  have deny : (guard False : Option Unit) = none := rfl
  unfold Side.signatureAt at sig
  split at sig
  · simp [Recursion.layout,bad,deny] at sig
  · have no : Loops.layout p name = none := by
      unfold Loops.layout
      rcases p.frames with _ | ⟨_,_ | _⟩ <;> simp [bad,deny]
    rw [no] at sig
    change Scalar.layout p name = some l at sig
    unfold Scalar.layout at sig
    generalize p.frames.filter (fun f => f.fn.id == p.entry) = entries at sig
    rcases entries with _ | ⟨_,_ | _⟩ <;> simp [bad,deny] at sig

private theorem sameLayout {p : V31.Module}
    (a : Side.signatureAt p name = some l) (b : Side.signatureAt p other = some r) : l = r := by
  have eq : name = other := (Prod.mk.inj (List.cons.inj ((named a).symm.trans (named b))).1).2
  subst other
  exact Option.some.inj (a.symm.trans b)

theorem direct_refused {c : Reference.Request} (inside : c.interval.inside 3 = true)
    (ok : GraphDerivable g) : validateRecursiveReference c doubleBIR squareBIR budget g = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨p,q,l,r,dp,dq,sl,sr,n,left,right⟩ := directAt ok valid inside
  obtain ⟨_,_,da,sa,seen⟩ := observation (bytes := doubleBIR) (name := Certificates.double.name)
    (x := 3) (z := .normal 6) (steps := returnLimit) (by decide +kernel)
  obtain ⟨_,_,db,sb,other⟩ := observation (bytes := squareBIR) (name := squareClaim.name)
    (x := 3) (z := .normal 9) (steps := returnLimit) (by decide +kernel)
  cases Option.some.inj (da.symm.trans dp)
  cases Option.some.inj (db.symm.trans dq)
  cases sameLayout sa sl
  cases sameLayout sb sr
  by_cases h : n = 6
  · subst n; exact Counter.disagrees other (by decide) right
  · exact Counter.disagrees seen (by simp [Ne.symm h]) left

theorem partial_refused {c : Reference.Request} (inside : c.interval.inside (2^32) = true)
    (ok : GraphDerivable g) : validateRecursiveReference c squareBIR squareBIR budget g = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,_,_,_,dp,_,sl,_,_,left,_⟩ := directAt ok valid inside
  obtain ⟨_,_,da,sa,seen⟩ := mul_refused.1
  cases Option.some.inj (da.symm.trans dp)
  cases sameLayout sa sl
  exact Counter.disagrees seen (by intro; contradiction) left

theorem infinite_refused {c : Reference.Request} (inside : c.interval.inside x = true)
    (dec : V31.decodeModule bytes = some p) (sig : Side.signatureAt p c.reference = some l)
    (run : Infinite p.image.code (Scalar.start l (Scalar.Bounded.inputs x) .frozen) path)
    (ok : GraphDerivable g) : validateRecursiveReference c bytes other budget g = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨_,_,_,_,dp,_,sl,_,_,left,_⟩ := directAt ok valid inside
  cases Option.some.inj (dp.symm.trans dec)
  cases Option.some.inj (sl.symm.trans sig)
  exact left.terminates _ run

end

section
open Generic

variable {s : Specification} {intent : Generic.Selection} {a : Application}
         {expected computed : String} {c : Reference.Request}

-- A digest or a shared word signature alone cannot change the judgment.
theorem generic_spec_selection (wrong : intent.purpose ≠ s.selection.purpose) :
    s.bind intent expected computed a g m = false :=
  Specification.wrong_constructor wrong

theorem generic_spec_reference (changed : a.other ≠ baseline) :
    (Specification.reference c baseline).validateWith a g m = false ∧
    (Specification.counterexample (.reference c baseline x n bad)).validateWith a g m = false :=
  Specification.changed_reference changed

theorem generic_spec_domain (diff : intent.interval ≠ some c.interval) :
    (Specification.reference c baseline).bind intent expected computed a g m = false ∧
    (Specification.counterexample (.reference c baseline x n bad)).bind intent expected computed a g m = false :=
  ⟨Specification.wrong_domain diff,Specification.wrong_domain diff⟩

theorem generic_spec_pin (wrong : expected ≠ computed) :
    s.bind intent expected computed a g m = false := Specification.wrong_digest wrong

theorem generic_spec_admission (wrong : intent.arguments ≠ .words [c.input] c.result [c.witness]) :
    (Specification.reference c baseline).bind intent expected computed a g m = false :=
  Specification.wrong_admission (.inl wrong)

-- Each change still decodes. Even an inout slot paired with an inout
-- convention cannot turn a scalar value into a mutable buffer.
theorem generic_spec_conventions :
    Certificates.scalarMoveCases scalarMoveBIR
      (fun _ m => (Generic.Entry.select m Certificates.scalarMove.name).isSome) = true := by
  decide +kernel

theorem generic_spec_image {p : Generic.Entry.Pin} (change : wire ≠ p.wire)
    (edit : a.other ≠ p.wire) :
    p.check wire = false ∧ (Specification.reference c p.wire).validateWith a g m = false :=
  ⟨Generic.Entry.Pin.changed change,(Specification.changed_reference (c := c) (x := 0)
    (n := 0) (bad := .mismatch 0 1) edit).1⟩

theorem generic_spec_roles {b : Generic.Scalar.Bounded}
    (wrong : bodyAt m 202 ≠ some b.domain ∨ bodyAt m 203 ≠ some b.function) :
    (Specification.mathematical b).validateWith a g m = false ∧
    (Specification.counterexample (.mathematical b x bad)).validateWith a g m = false :=
  Specification.wrong_bodies wrong

end

section
open Generic.Safety SafetyPlans

-- A narrower header still covers entry and passes its own body.
-- Only the incoming edge from the latch invalidates this proposal.
theorem generic_safety_predecessor :
    let bad := {plan with heads := cuts 254}
    bad.cover (loop false).initial 0 = true ∧
    block (loop false) bad 0 = true ∧ block (loop false) bad 1 = true ∧
    block (loop false) bad 2 = false ∧ check (loop false) targets bad = false := by
  decide +kernel

-- The new literal fits the same proposed interval. It kills the
-- relation needed for subtraction, as does dropping the branch fact.
theorem generic_safety_difference :
    check (loop true) targets plan = false ∧
    check (loop false) targets {plan with heads := cuts 255 false} = false := by
  decide +kernel

theorem generic_safety_width :
    check (loop false) targets (changed ⟨16,false⟩) = false := by decide +kernel

theorem generic_safety_signedness :
    check (loop false) targets (changed ⟨8,true⟩) = false := by decide +kernel

theorem generic_safety_guard :
    check (loop false) targets {plan with sites := targets.tail} = false ∧
    check (loop false) targets.reverse {plan with sites := targets.reverse} = false := by
  decide +kernel

theorem generic_safety_transfer :
    check (loop false) targets {plan with results := ranges 254} = false ∧
    check (loop false) targets {plan with results := plan.results.dropLast} = false := by
  decide +kernel

-- The original comparison dominates the access in all of these
-- programs. The intervening row changes which extent it describes.
theorem generic_safety_stale :
    check (memory (.guard (.bufPop 3 0 8) .checked)) indexSites (bufferPlan byteRange) = false ∧
    check (memory (.resize (.truncate 0 0 8))) indexSites (bufferPlan sizes) = false ∧
    check (memory (.resize (.truncate 0 4 8))) indexSites (bufferPlan zero) = false ∧
    check (memory (.copy (.slot 0) (.slot 1) true)) indexSites (bufferPlan sizes) = false := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem generic_safety_gap :
    check (memory keepLength 1) indexSites (bufferPlan sizes) = false ∧
    check (memory keepLength) indexSites (bufferPlan sizes 0) = false ∧
    check (memory keepLength) indexSites (bufferPlan sizes 2) = false := by
  decide +kernel

theorem generic_safety_alias :
    check (memory (.copy (.reg 5) (.slot 0) true)) indexSites (bufferPlan sizes) = false ∧
    check (memory (.copy (.reg 5) (.slot 0) false)) indexSites (bufferPlan sizes) = false ∧
    check (memory (.drop 0)) indexSites (bufferPlan zero) = false ∧
    let loan := Head.mk [] [] [(.slot 0,⟨.buf 8 true,sizes⟩)]
    (transfer loan.start (.copy (.reg 5) (.slot 0) true) sizes false).isNone ∧
    (transfer loan.start (.resize (.truncate 0 4 8)) zero false).isNone ∧
    (transfer loan.start (.guard (.bufGet 3 0 0 8) .checked) byteRange true).isNone := by
  decide +kernel

theorem generic_safety_extent :
    let a := (Head.mk [(.reg 0,⟨1,1⟩)] [] [(.slot 0,⟨.seq ⟨8,.owned 2⟩,⟨2,2⟩⟩)]).start
    let read := fun w n => transfer a (.guard (.load 1 0 0 ⟨w,.owned n⟩) .checked) byteRange true
    (read 8 2).isSome ∧ (read 8 3).isNone ∧ (read 16 2).isNone ∧
    (transfer a (.guard (.store 0 0 1 ⟨8,.owned 2⟩) .checked) ⟨2,2⟩ true).isNone ∧
    (transfer a (.guard (.load 1 0 2 ⟨8,.owned 2⟩) .checked) byteRange true).isNone ∧
    (transfer a (.resize (.filled 2 0 1 8)) sizes false).isNone := by
  decide +kernel

theorem generic_safety_boundary :
    let a := (Head.mk [(.reg 0,⟨2,2⟩)] [] [(.slot 0,⟨.buf 8 false,⟨2,2⟩⟩)]).start
    let empty := replace a (.slot 0) ⟨.buf 8 false,zero⟩
    (transfer a (.guard (.bufGet 1 0 0 8) .checked) byteRange true).isNone ∧
    (transfer a (.guard (.bufGet 1 0 0 8) .proved) byteRange true).isNone ∧
    (transfer empty (.guard (.bufPop 1 0 8) .checked) byteRange true).isNone ∧
    (transfer empty (.guard (.bufPop 1 0 8) .proved) byteRange true).isNone := by
  decide +kernel

open Multisite in
theorem generic_safety_resize_rows :
    openRow [0,0,52,0,2,0,2,0,0] ownedLayout ∧
    openRow [0,0,52,0,1,0,1,0,0] ownedLayout ∧
    openRow ([0,0,56] ++ vecField ++ [1,0,0]) ownedLayout ∧
    openRow ([0,0,57,1] ++ vecField ++ [0,0,0]) ownedLayout ∧
    openRow ([0,0,58] ++ vecField ++ [2,0,0]) ownedLayout ∧
    openRow ([0,0,58] ++ vecField ++ [1,0,0]) {ownedLayout with slotKinds := [5]} := by
  decide +kernel

open Multisite in
theorem generic_safety_array_rows :
    let l := arrayLayout 32 4
    openRow (arrayCopy.set 3 1) l ∧ openRow (arrayCopy.set 3 2) l ∧
    openRow (arrayCopy.set 4 2) l ∧ openRow (arrayCopy.set 2 4) l ∧
    openRow arrayCopy (arrayLayout 64 3) ∧
    openRow arrayCopy {l with types := l.types.set 1 (.float 64)} ∧
    openRow arrayCopy {l with types := l.types.set 1 (.number ⟨32,false⟩)} ∧
    row vecSet {ownedLayout with slotKinds := [4],types := vecTypes.set 0 (.float 64)} = none := by
  decide +kernel

theorem generic_safety_payload (t : Generic.Simd) (a : Facts) (multi : 2 ≤ t.count)
    (live : a.vector t (.reg x) = some true) (d : Loc) :
    let n := t.format.nan
    t.Choice (.reduceAdd x) (.word n) (.word (n+1)) ∧
    simdStep a d t (.reduceAdd x) ⟨n,n⟩ = none := by
  intro n
  exact ⟨.sum rfl multi (Generic.Produced.alternative _).1,
    narrow_nan live multi (fun h => Nat.not_succ_le_self n h.2)⟩

theorem generic_safety_transport (f : Generic.FP) (x : Nat) :
    ¬ (Generic.Simd.mk f 1).Choice (.reduceAdd x) (.word f.nan) (.word (f.nan+1)) ∧
    ¬ (Generic.FP.Op.bitcast f x).Choice f.nan (f.nan+1) ∧
    ¬ Generic.Produced f f.nan (f.infinity+1) ∧
    ¬ Generic.Produced f f.nan (2^f.width+f.nan) := by
  refine ⟨?_,Nat.ne_of_lt (Nat.lt_succ_self _),?_,?_⟩
  · intro step
    have eq := step.exact (fun _ _ _ bad => nomatch bad) (fun _ _ => Nat.lt_succ_self _)
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (Generic.Datum.word.inj eq)
  · intro bad
    have high := bad.bounds.1
    exact (by cases f <;> decide : ¬ f.nan ≤ f.infinity+1) high
  · intro bad
    exact Nat.not_lt_of_ge (Nat.le_add_right ..) bad.bounds.2

theorem generic_safety_inactive :
    let a : Facts := {
      base := (Head.mk [] [] []).start
      data := fun _ => some (.fields (.variant 0 0) [byteRange])}
    let read := fun (b : Facts) k => advanceFacts (loop false).closure b
      (.variantRead 0 0 (.slot 0) k 0 []) byteRange false
    (read a 0).isSome ∧ (read a 1).isNone ∧ (read (a.released 0) 0).isNone ∧
      (advanceFacts (loop false).closure a (.update 0 1 [(.variant 0 1,0)] false) zero false).isNone := by
  decide +kernel

theorem generic_safety_effects :
    let a := Facts.plain (Head.mk [] [] []).start
    let c : Closure := ⟨[(⟨1,0,0⟩,{action := .effect []})],0,[(1,0)]⟩
    (callStep c a 0 64 1 [] sizes).isNone ∧
    (callStep {c with readOnly := []} a 0 64 1 [] sizes).isNone ∧
    (advanceFacts c a (.effect []) sizes false).isNone ∧
    (advanceFacts c a (.effect []) sizes true).isNone ∧
    check (loop false) [] {plan with sites := []} = false := by
  decide +kernel

theorem generic_safety_third (pl : Generic.Safety.Plan) :
    check countdown [division.site] pl = false := third_visit.2.2.2 pl

theorem generic_safety_successive (pl : Generic.Safety.Plan) :
    Multisite.observe twice.code beginRun 6
      ⟨⟨0,0,6⟩,0,.arithmetic 5 word32 .div 4 3,none,[]⟩ = some (⟨0,0,6⟩,true) ∧
    check twice [⟨0,0,6⟩] pl = false := by
  refine ⟨rfl,?_⟩
  exact zero_divisor (p := twice) (empty_input _ _ _) (.head _) successive.1
    (i := {action := .guard (.arithmetic 5 word32 .div 4 3) .checked}) rfl rfl successive.2.2.2 pl

-- A candidate cannot delete a BufPop, NoWrap or IndexMax premise, even
-- when it presents a complete, disjoint list of checked requests.
theorem generic_safety_omission (pl : Generic.Safety.Plan)
    (missing : (⟨0,0,0⟩ : Generic.Site) ∉ pl.sites ∨ (⟨0,0,1⟩ : Generic.Site) ∉ pl.sites ∨
      (⟨0,0,2⟩ : Generic.Site) ∉ pl.sites) :
    check premises (premises.inventory true) pl = false := by
  rcases missing with h|h|h <;> apply missing_target _ h <;> decide

theorem generic_safety_maximum :
    let a := (Head.mk [(.reg 0,⟨1,1⟩)] [] [(.slot 0,⟨.seq ⟨8,.owned 2⟩,⟨2,2⟩⟩)]).start
    let load := fun n => transfer a (.guard (.load 1 0 0 ⟨8,.owned 2⟩) (.indexMax n)) byteRange true
    (load 1).isSome ∧ (load 0).isNone := by decide +kernel

theorem generic_safety_consumer (wire : Generic.V31.decodeModule src = some m)
    (named : m.names.filter (fun n => n.1 == m.entry) = [(m.entry,name)]) (wrong : name ≠ other) :
    authorize other src dst plans rs = false := by
  apply wrong_consumer wire
  rw [named]
  simp [wrong]

theorem generic_safety_reentry (pl : Generic.Safety.Plan) :
    check callback [⟨0,0,0⟩] pl = false ∧
    let c : Closure := ⟨[(⟨1,0,0⟩,{action := .direct 0 64 1 [] []})],0,[(1,0)]⟩
    (callStep c (Facts.plain (Head.mk [] [] []).start) 0 64 1 [] sizes).isNone := by
  exact ⟨callback_refused pl,by decide +kernel⟩

end

open Generic.Recursion in
theorem interval_refused :
    let low := Endpoint.low 2
    let high := Endpoint.high 7
    let check := Prefix.accepts ⟨2,7⟩ .i64
    let yes := Prefix.branch high .other .denied
    check (.branch low yes .denied) = true ∧
    check (.branch low yes .other) = false ∧
    check (.branch low (.branch high .other .other) .denied) = false ∧
    check (.branch low (.branch (.high 6) .other .denied) .denied) = false ∧
    check (.branch low (.branch high .other (.branch  .other .other .denied)) .denied) = false ∧
    check (.branch low .other .denied) = false := by decide +kernel

open Oath.BIR.Generic.Immutable Checks.Views

theorem generic_immutable_attribution :
    trapCases callBIR (Arrays.bounded readBIR 1) = true ∧
    (AttributedTrap.requiresClause 0 (some 6) 1 (some 0)).matchesExit .denied = false ∧
    (AttributedTrap.assertionFailed 0 (some 1)).matchesExit (.proofGap (some 1)) = false := by
  decide +kernel

theorem generic_immutable_outside {c : Spec} {request : Request}
    (spec : c.Interprets s) (h : Generic.Checked m D) (outside : s.safe request.witness = false) :
    c.trapWith request fault bytes m steps = false := by
  cases ok : c.trapWith request fault bytes m steps with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,inside,_⟩ := (c.trap_refutes spec h ok).1
    rw [outside] at inside
    contradiction

def viewSample (bytes : List Nat) (xs : Inputs) (steps : Nat) :=
  (Generic.Immutable.decode bytes).bind fun p =>
    Generic.Immutable.runSteps p.code steps (Generic.Immutable.start xs)

def ViewTrace (bytes : List Nat) (xs : Inputs) (o : Outcome) :=
  ∃ p e, Generic.Immutable.decode bytes = some p ∧
    Generic.Execution p.code (Generic.Immutable.start xs) e ∧ Generic.Immutable.outcome e = some o

theorem generic_immutable_trace (e : viewSample bytes xs steps = some o) : ViewTrace bytes xs o := by
  obtain ⟨p,h,run⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨_,fin,obs⟩ := Generic.Immutable.observe_sound run
  exact ⟨p,_,h,fin,obs⟩

theorem generic_immutable_refusal {c : Spec} (spec : c.Interprets s) (h : Generic.Checked m D)
    (ty : xs.map Arg.ty = c.params) (inside : s.safe xs = true) (trace : ViewTrace bytes xs o)
    (wrong : ∀ n, s.post xs n → o ≠ .normal n) : c.validateWith r bytes g m = false := by
  obtain ⟨_,_,dec,fin,obs⟩ := trace
  obtain ⟨_,_,stop⟩ := fin.finish .start
  apply c.refuse h spec dec ty inside stop
  rintro n post rfl
  exact wrong n post (Option.some.inj obs.symm)

-- The last read of the mixed entry is a[0]. Change both the ownership
-- place and the instruction to b[0]. Both links are executable and the
-- two scalar arguments stay at their original positions.
def pickBIR : List Nat := fixture% "views/mixed"
def swappedBIR := (pickBIR.set 668 2).set 678 2
def picked : Inputs := [.view (some 2) [8,5],.u64 1,.view none [9,5],.u32 17]

def viewRun (bytes : List Nat) (xs : Inputs) : Option Generic.Scalar.Answer := do
  let p ← Generic.Immutable.decode bytes
  guard (Total.eligible p xs)
  let b ← Generic.Immutable.recover p none
  return b.run (views xs) (fun _ _ => .fault) (scalars xs) 0

theorem generic_immutable_runs (ok : viewRun bytes xs = some (.returned n)) :
    ViewTrace bytes xs (.normal n) := by
  obtain ⟨p,dec,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,walk,ok⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at valid
  split at valid
  · next fits =>
    exact ⟨p,_,dec,Generic.Immutable.recover_sound (k := 0) (call := fun _ _ => .fault)
      walk (fun _ h => nomatch h) fits.1 fits.2 (Option.some.inj ok),rfl⟩
  · contradiction

theorem generic_immutable_certificate :
    ViewTrace pickBIR picked (.normal 8) ∧ ViewTrace swappedBIR picked (.normal 9) :=
  ⟨generic_immutable_runs (by decide +kernel),generic_immutable_runs (by decide +kernel)⟩

theorem generic_immutable_swap {c : Spec} (spec : c.Interprets s) (h : Generic.Checked m D)
    (ty : picked.map Arg.ty = c.params) (inside : s.safe picked = true)
    (precise : ∀ n, s.post picked n → n = 8) : c.validateWith r swappedBIR g m = false := by
  apply generic_immutable_refusal spec h ty inside generic_immutable_certificate.2
  intro n post
  rw [precise n post]
  nofun

-- The changed array length is well-formed on the wire. It cannot
-- inherit the old entry signature even if both reads are in bounds.
theorem generic_immutable_extent {c : Spec} (ty : picked.map Arg.ty = c.params) :
    c.validateWith r (pickBIR.set 109 3) g m = false := by
  have size : (Generic.Immutable.decode (pickBIR.set 109 3)).any (fun p =>
      decide (p.main.params ≠ picked.map Arg.ty)) = true := by decide +kernel
  obtain ⟨p,dec,bad⟩ := (Option.any_eq_true ..).mp size
  exact c.refuse_signature dec (.inl (ty ▸ of_decide_eq_true bad))

-- Change the width of the sequence element, change the target of the
-- direct call, or change just one of the two Index projections.
theorem generic_immutable_wire :
    (Generic.Immutable.decode (readBIR.set 105 1)).isNone = true ∧
    (Generic.Immutable.decode (callBIR.set 390 0)).isNone = true ∧
    (Generic.Immutable.decode (readBIR.set 238 1)).isNone = true ∧
    (Generic.Immutable.decode (readBIR.set 250 1)).isNone = true := by decide +kernel

theorem generic_immutable_total (h : Generic.Checked m D) (trace : ViewTrace bytes xs o)
    (eligible : (Generic.Immutable.decode bytes).any (fun p => decide (Total.eligible p xs)) = true)
    (wrong : ∀ n, o ≠ .normal n) : Total.validateWith r bytes g m = false := by
  obtain ⟨_,_,dec,fin,obs⟩ := trace
  obtain ⟨_,_,stop⟩ := fin.finish .start
  rw [dec,Option.any_some] at eligible
  apply Total.refuse h dec (of_decide_eq_true eligible) stop
  rintro n rfl
  exact wrong n (Option.some.inj obs.symm)

-- Change the literal index to 2, restrict IndexMax to 1, or reverse
-- both scalar arguments of the leaf. The last fault belongs to the caller.
theorem generic_immutable_faults (h : Generic.Checked m D) :
    Total.validateWith r (Arrays.atTwo readBIR) g m = false ∧
    Total.validateWith r (Arrays.bounded readBIR 1) g m = false ∧
    Total.validateWith r ((callBIR.set 393 6).set 396 5) g m = false := by
  exact ⟨generic_immutable_total h (xs := marked [1]) (o := .trap .bounds (some 1))
      (generic_immutable_trace (steps := 2) (by decide +kernel)) (by decide +kernel) (by intro; nofun),
    generic_immutable_total h (xs := marked [1,2,3]) (o := .proofGap (some 1))
      (generic_immutable_trace (steps := 2) (by decide +kernel)) (by decide +kernel) (by intro; nofun),
    generic_immutable_total h (xs := marked [0]) (o := .trap .requiresClause (some 6))
      (generic_immutable_trace (steps := 13) (by decide +kernel)) (by decide +kernel) (by intro; nofun)⟩

def Rejected (bytes : List Nat) (xs : Inputs) (o : Outcome) :=
  ViewTrace bytes xs o ∧
    ∀ r g, GraphDerivable g → claim.validate r bytes g = false

theorem mismatchView (ty : xs.map Arg.ty = claim.params) (inDomain : meaning.safe xs = true)
    (wrong : o ≠ Outcome.normal 1) (steps : Nat) (e : viewSample bytes xs steps = some o) :
    Rejected bytes xs o := by
  have trace := generic_immutable_trace e
  refine ⟨trace,?_⟩
  intro r g ok
  obtain ⟨_,_,E,_,d⟩ := ok
  apply generic_immutable_refusal interprets (checked_interface d) ty inDomain trace
  intro n post
  have eq : n = 1 := post.2 rfl
  rw [eq]
  exact wrong

theorem read_refused : Rejected readBIR (marked []) (.trap .bounds (some 1)) :=
  mismatchView rfl (by decide) (by decide) readLimit (by decide +kernel)

theorem total_refused (ok : GraphDerivable g) :
    Total.validate req readBIR g = false := by
  obtain ⟨_,_,E,_,d⟩ := ok
  exact generic_immutable_total (checked_interface d) read_refused.1 (by decide +kernel) (by intro; nofun)

theorem call_refused : Rejected callBIR (marked [0]) (.normal 0) :=
  mismatchView rfl (by decide) (by decide) stepLimit (by decide +kernel)

theorem budget :
    let runs := [doubleBIR,branchBIR,squareBIR,repeatedBIR,riseBIR,fieldBIR,readBIR,callBIR]
    runs.length = 8 ∧ WordCases.all.length = 8 ∧
    2 * arithmeticLimit + 2 * returnLimit + 1 + branchLimit + readLimit + stepLimit + 3 * callLimit +
      4 * cellLimit + nestLimit + 2 * cellSteps + 2 * lateSteps +
      (WordCases.all.map WordCases.Case.steps).sum + Multisite.guardSteps + Multisite.mixedSteps ≤ 512 ∧
      ((Multisite.mixedBytes :: cellsBIR :: nestBIR :: runs).map List.length).sum ≤ 8192 := by decide +kernel

theorem ground_stutter (l : Ground.Link (fun _ _ : Unit => True) (fun _ _ : Unit => False)) :
    ¬l.rel () () := by
  intro h
  obtain ⟨_,_,p,_,drop⟩ := l.next (y := ()) h trivial
  cases p with
  | nil => exact Nat.lt_irrefl _ (drop rfl)
  | more _ e => exact e

theorem ground_prefix :
    ¬∀ n y, Ground.Path (fun x z : Nat => z = x+1) 0 n y → y = 0 ∨ y = 2 := by
  intro safe
  obtain ⟨_,p,left,right⟩ := Ground.endpoints
  exact (safe _ _ p).elim left right

open Ground Ground.LoopExample Ground.Replies in
theorem ground_payload (w : Generic.World) :
    Generic.Wide (code true) (atRow w 1 0 0) (atRow w 1 1 payload) ∧
    ¬must (Generic.Wide (code true)) (atRow w 1 0 0)
      (fun j => ∀ x, j = atRow w 1 1 x → ∃ c ∈ labels, hole c x = false) := by
  have edge : Generic.Wide (code true) (atRow w 1 0 0) (atRow w 1 1 payload) :=
    (choices true).mpr ⟨payload,lost.1,rfl⟩
  refine ⟨edge,?_⟩
  intro h
  obtain ⟨_,_,e⟩ := h.2 _ edge payload rfl
  exact Bool.false_ne_true e.symm

open Ground.LoopExample Ground.Replies in
theorem ground_child :
    let bad : Mask := fun _ _ => false
    let child := pick bad payload labels (controls.2.1 payload lost.1)
    child.val = false ∧ ¬correct .f32 child.val payload ∧ ¬Checked bad :=
  ⟨rfl,Bool.false_ne_true,fun h => controls.2.2 h.sound⟩

section
open Ground.GroundGate

variable {hash : Digest} {k : Key} {r : Route} {base out : Bytes} {c : Completion}

theorem ground_profiles :
    supported wasm ∧ supported linux ∧
    !supported {linux with kind := .executable} ∧ !supported {linux with kind := .archive} ∧
    !supported {wasm with release := false} ∧ !supported {linux with lto := true} ∧
    !supported {wasm with mixed := true} ∧ !supported {linux with kind := .wasmModule} := by
  decide +kernel

theorem ground_substitution (changed : c.artifact.bytes ≠ out) :
    join hash k r base out c = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact changed (congrArg Artifact.bytes (binding ok).2.2.2.2.2)

theorem ground_missing {l : Leaf} (wanted : l ∈ k.leaves) (missing : l ∉ c.subject.leaves) :
    join hash k r base out c = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact missing (by rw [(binding ok).2.1]; exact wanted)

theorem ground_role (wrong : c.artifact.role = .baseline) :
    join hash k r base out c = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [(binding ok).2.2.2.2.2] at wrong
  contradiction

-- Swap just the release digest, leaving even the target label intact.
theorem ground_cross {l : Leaf} {other : Bytes}
    (head : k.leaves = l :: rest) (different : hash other ≠ hash l.release.candidate)
    (swap : c.releases = ⟨k.profile.triple,l.unit,hash l.release.original,hash other⟩ :: tail) :
    join hash k r base out c = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [(binding ok).2.2.1, Ground.GroundGate.releases, head] at swap
  exact different (congrArg Release.after (List.cons.inj swap).1).symm

theorem ground_hidden_lowering (k : Key) (hash : Digest) (r : Route) (base : Bytes) :
    HiddenLowering.lower 1 = HiddenLowering.lower 0 ∧
    join hash (HiddenLowering.pin k 0) r base (HiddenLowering.lower 0)
      (complete hash (HiddenLowering.pin k 1) r base (HiddenLowering.lower 1)) = false :=
  ⟨rfl,Bool.eq_false_iff.mpr fun ok => HiddenLowering.distinct k (binding ok).2.1.symm⟩

theorem ground_hidden_sidecar (check : Bytes → Nat → Bool) (word : Nat)
    (sound : ∀ n h, check (HiddenLowering.lower n) h = true → HiddenLowering.read n word = some word) :
    check (HiddenLowering.lower 0) 1 = false :=
  HiddenSidecar.uniform check word sound 1

end

open Checks.Wasm in
theorem wasm_section :
    (Oath.Wasm.decode (guards.set 9 10)).isNone ∧ (Oath.Wasm.decode (guards.set 42 27)).isNone ∧
    (Oath.Wasm.decode (guards.take 104)).isNone ∧ (Oath.Wasm.decode (guards ++ [0])).isNone ∧
    (Oath.Wasm.decode (guards ++ [4,1,0])).isNone := by decide +kernel

open Oath.Wasm in
theorem wasm_leb :
    u32 [128] = none ∧ u32 [128,128,128,128,128,0] = none ∧
    u32 [255,255,255,255,16] = none ∧ i32 [128,128,128,128,8] = none ∧
    i64 [128,128,128,128,128,128,128,128,128,1] = none ∧
    s33 [128,128,128,128,16] = none := by decide +kernel

-- A well-formed edit can still invalidate an earlier entry binding.
open Oath.Wasm Checks.Wasm in
theorem wasm_shifted :
    (readEntry (guards.set 54 1) runName).isSome ∧
    checkEntry (guards.set 54 1) runName expected = false ∧
    (readEntry (guards.set 67 2) runName).isSome ∧
    checkEntry (guards.set 67 2) runName expected = false := by decide +kernel

open Oath.Wasm Checks.Wasm in
theorem wasm_call :
    (Oath.Wasm.decode (guards.set 54 3)).isNone ∧ (Oath.Wasm.decode (mixed.set 74 0)).isSome ∧
    (readEntry (mixed.set 74 0) mixName).isNone := by decide +kernel

open Checks.Wasm in
theorem wasm_indices :
    (Oath.Wasm.decode (guards.set 22 2)).isNone ∧ (Oath.Wasm.decode (guards.set 38 3)).isNone ∧
    (Oath.Wasm.decode (guards.set 49 3)).isNone ∧ (Oath.Wasm.decode (mixed.set 103 2)).isNone ∧
    (Oath.Wasm.decode (mixed.set 165 1)).isNone ∧ (Oath.Wasm.decode (mixed.set 173 1)).isNone := by decide +kernel

open Checks.Wasm in
theorem wasm_relaxed :
    (Oath.Wasm.decode ((vector.set 63 0x80).set 64 2)).isNone ∧
    (Oath.Wasm.decode ((vector.set 63 0x93).set 64 2)).isNone ∧
    (Oath.Wasm.decode (vector.set 100 4)).isNone := by decide +kernel

theorem generic_switch_keys :
    (BIR.Generic.V31.switchCases ⟨8,true⟩ [(0x1f9,1)]).isNone ∧
    (BIR.Generic.V31.switchCases ⟨8,true⟩ [(249,1),(0xfffffffffffffff9,2)]).isNone ∧
    (BIR.Generic.V31.switchCases ⟨8,false⟩ [(0xfffffffffffffff9,1)]).isNone := by decide +kernel

theorem wasm_stack : Checks.Wasm.Execution.badStacks = true := by decide +kernel
theorem wasm_payloads : Checks.Wasm.Execution.badPayloads = true := by decide +kernel
theorem wasm_bounds : Checks.Wasm.Execution.badMemory = true := by decide +kernel
theorem wasm_choices : Checks.Wasm.Execution.badChoices = true := by decide +kernel
theorem wasm_record : Checks.Wasm.Execution.badRecords = true := by decide +kernel
theorem wasm_reuse : Checks.Wasm.Execution.noReuse = true := by decide +kernel
theorem wasm_branch_destination : Checks.Wasm.Structural.wrongBranch = true := by decide +kernel
theorem wasm_scalar_code : Checks.Wasm.Structural.wrongCode = true := by decide +kernel
theorem wasm_recursive_call : Checks.Wasm.Structural.noCall = true := by decide +kernel
theorem wasm_dispatch_pc : Checks.Wasm.Structural.wrongPC = true := by decide +kernel
theorem wasm_frame_overlap : Checks.Wasm.Linear.overlap = true := by decide +kernel
theorem wasm_view_width : Checks.Wasm.Linear.wrongShape = true := by decide +kernel
theorem wasm_descriptor :
    let s : Wasm.Structural.Linear.Space := ⟨65536,2^32⟩
    let valid := Wasm.Structural.Linear.mapped s
    valid 16 536870912 = false ∧ valid (2^32-4) 1 = false ∧ valid (2^32-3) 1 = false ∧
      valid 0 1 = false ∧ valid 16 (2^32) = false ∧ valid 12 1 = false := by decide +kernel
theorem wasm_load_offset : Checks.Wasm.Linear.loadOffset = true := by decide +kernel
theorem wasm_store_offset : Checks.Wasm.Linear.storeOffset = true := by decide +kernel
theorem wasm_memory_stride : Checks.Wasm.Linear.stride = true := by decide +kernel
theorem wasm_load_width : Checks.Wasm.Linear.width = true := by decide +kernel
theorem wasm_heap_invalidated : Checks.Wasm.Heap.invalidated = true := by decide +kernel
theorem wasm_heap_services : Checks.Wasm.Heap.broken = true := by decide +kernel
theorem wasm_heap_overlap : Checks.Wasm.Heap.overlaps = true := by decide +kernel
theorem wasm_heap_denied : Checks.Wasm.Heap.denied = true := by decide +kernel
theorem wasm_heap_get : Checks.Wasm.Heap.badGet = true := by decide +kernel
theorem wasm_heap_set : Checks.Wasm.Heap.badSet = true := by decide +kernel
theorem wasm_heap_pop : Checks.Wasm.Heap.badPop = true := by decide +kernel
theorem wasm_heap_byte : Checks.Wasm.Heap.badByte = true := by decide +kernel
theorem wasm_heap_load : Checks.Wasm.Heap.changedLoad = true := by decide +kernel
theorem wasm_heap_store : Checks.Wasm.Heap.changedStore = true := by decide +kernel
theorem wasm_heap_call : Checks.Wasm.Heap.changedService = true := by decide +kernel

-- Even a neutral right operand requires arithmetic on a signaling NaN.
theorem wasm_float_signal (f : Oath.BIR.Generic.FP) {k a : Nat} (b : Nat)
    (tag : 16 ≤ k ∧ k ≤ 19) (signal : f.infinity < f.mag a ∧ f.mag a < f.nan) :
    ¬ Oath.BIR.Generic.Produced f (f.binary k a b) a := by
  rw [Oath.BIR.Generic.Safety.nan_binary f (Nat.lt_of_le_of_lt tag.2 (by decide)) (.inl signal.1),
    Oath.BIR.Generic.Produced.quiet]
  exact fun h => Nat.not_le_of_lt signal.2 h.2

theorem wasm_float_elisions : Checks.Wasm.Float.elisions = true := by decide +kernel
theorem wasm_float_opcode : Checks.Wasm.Float.scalarChanged = true := by decide +kernel
theorem wasm_float_copy : Checks.Wasm.Float.quietCopy = true := by decide +kernel
theorem wasm_float_cast : Checks.Wasm.Float.quietCast = true := by decide +kernel
theorem wasm_float_neg : Checks.Wasm.Float.quietNeg = true := by decide +kernel
theorem wasm_float_abs : Checks.Wasm.Float.quietAbs = true := by decide +kernel
theorem wasm_float_select : Checks.Wasm.Float.quietSelect = true := by decide +kernel
theorem wasm_float_order : Checks.Wasm.Float.reassociated = true := by decide +kernel
theorem wasm_float_lane : Checks.Wasm.Float.laneChanged = true := by decide +kernel
theorem wasm_float_mask : Checks.Wasm.Float.maskChanged = true := by decide +kernel
theorem wasm_float_relaxed : Checks.Wasm.Float.relaxed = true := by decide +kernel

theorem wasm_wrapper_bypass : Checks.Wasm.Wrappers.bypass = true := by decide +kernel
theorem wasm_wrapper_code : Checks.Wasm.Wrappers.recordEdit 6 9 7 = true := by decide +kernel
theorem wasm_wrapper_origin : Checks.Wasm.Wrappers.recordEdit 5 8 7 = true := by decide +kernel
theorem wasm_wrapper_function : Checks.Wasm.Wrappers.recordEdit 5 9 6 = true := by decide +kernel
theorem wasm_wrapper_export : Checks.Wasm.Wrappers.shifted = true := by decide +kernel
theorem wasm_wrapper_write : Checks.Wasm.Wrappers.displaced = true := by decide +kernel
theorem wasm_wrapper_handler : Checks.Wasm.Wrappers.handlerEdit = true := by decide +kernel
theorem wasm_wrapper_poison : Checks.Wasm.Wrappers.poisonEdit = true := by decide +kernel

theorem wasm_complete_arithmetic : Checks.Wasm.Complete.arithmetic = true := by decide +kernel
theorem wasm_complete_branch : Checks.Wasm.Complete.branch = true := by decide +kernel
theorem wasm_complete_memory : Checks.Wasm.Complete.memory = true := by decide +kernel
theorem wasm_complete_view : Checks.Wasm.Complete.view = true := by decide +kernel
theorem wasm_complete_byte : Checks.Wasm.Complete.byte = true := by decide +kernel
theorem wasm_complete_service : Checks.Wasm.Complete.service = true := by decide +kernel
theorem wasm_complete_scalar : Checks.Wasm.Complete.scalar = true := by decide +kernel
theorem wasm_complete_simd : Checks.Wasm.Complete.simd = true := by decide +kernel
theorem wasm_complete_elision : Checks.Wasm.Complete.elision = true := by decide +kernel
theorem wasm_complete_wrapper : Checks.Wasm.Complete.wrapper = true := by decide +kernel
theorem wasm_complete_record : Checks.Wasm.Complete.record = true := by decide +kernel
theorem wasm_complete_reserved : Checks.Wasm.Complete.reserved = true := by decide +kernel
theorem wasm_complete_latch : Checks.Wasm.Complete.latch = true := by decide +kernel
theorem wasm_complete_export : Checks.Wasm.Complete.exportIndex = true := by decide +kernel
theorem wasm_complete_sibling : Checks.Wasm.Complete.sibling = true := by decide +kernel

section
open Oath.BIR.Generic.OCV

theorem generic_ocv_binding (wrong : h ≠ d ∨ b ≠ a) : intact h d b a = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨digest,subject⟩ := intact_iff.mp ok
  exact wrong.elim (· digest) (· subject)

theorem generic_ocv_point {x : Point} (wrong : x.inputs ≠ xs) :
    confirm p steps i xs x = false := by
  simp [confirm,wrong]

theorem generic_ocv_observation {x : Point} (wrong : run p steps i ≠ some x.observed) :
    confirm p steps i xs x = false := by
  simp [confirm,wrong]

theorem generic_ocv_attribution {x : Point} (actual : run p steps i = some (.trap k site clause))
    (reported : x.observed = .trap j loc failed)
    (wrong : k ≠ j ∨ site ≠ loc ∨ clause ≠ failed) :
    confirm p steps i xs x = false := by
  apply generic_ocv_observation
  rw [actual,reported]
  intro eq
  cases eq
  simp at wrong

theorem generic_ocv_entry (s : Generic.State) :
    stopped p s .denied = none ∧ stopped p s (.trap 4 o none) = none ∧
    stopped p s (.proofGap o) = none ∧ run p 0 (.run s,w) = none := by
  simp [stopped,guard,run]

theorem generic_ocv_outside {c : Words} {x : Point}
    (h : Generic.Checked m D) (spec : c.Reads D x.inputs false value)
    (valid : x.valid = true) : scalarRoots c x m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have yes := (scalar_sound h spec ok valid).1
  contradiction

theorem generic_ocv_view_domain {c : Spec} {x : Point}
    (h : Generic.Checked m D) (spec : c.Interprets s)
    (outside : s.safe x.inputs = false) (valid : x.valid = true) : viewRoots c x m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have yes := (view_sound h spec ok valid).1
  rw [outside] at yes
  contradiction

theorem generic_ocv_literal :
    narrow ⟨8,true⟩ (2^64-1) = some 255 ∧ narrow ⟨8,true⟩ (2^64-129) = none ∧
    narrow ⟨8,false⟩ (2^64-1) = none ∧ narrow ⟨8,true⟩ 511 = none := by decide +kernel

end

theorem wasm_llvm_arithmetic : Checks.Wasm.LLVM.arithmetic = true := by decide +kernel
theorem wasm_llvm_condition : Checks.Wasm.LLVM.condition = true := by decide +kernel
theorem wasm_llvm_destination : Checks.Wasm.LLVM.destination = true := by decide +kernel
theorem wasm_llvm_arms : Checks.Wasm.LLVM.arms = true := by decide +kernel
theorem wasm_llvm_code : Checks.Wasm.LLVM.code = true := by decide +kernel
theorem wasm_llvm_record : Checks.Wasm.LLVM.record = true := by decide +kernel
theorem wasm_llvm_reserved : Checks.Wasm.LLVM.reserved = true := by decide +kernel
theorem wasm_llvm_elisions : Checks.Wasm.LLVM.elisions = true := by decide +kernel

theorem wasm_llvm_width :
    Wasm.LLVM.valid [⟨0,8,.i32⟩] [.word 255] ∧
    ¬ Wasm.LLVM.valid [⟨0,8,.i32⟩] [.word 256] ∧
    ¬ Opt.Release.Platform.web.extent 4 536870912 ∧
    ¬ Opt.Release.Platform.web.extent (2^32-4) 1 := by decide +kernel

theorem wasm_llvm_sidecar {j : Wasm.LLVM.Job} {bs : Wasm.Bytes} {u : Wasm.LLVM.UnitSpec}
    (mem : u ∈ j.units) (bad : (u.prove j.baseline bs).isSome = false) :
    ∀ hint, j.check bs hint = false := Wasm.LLVM.Job.refuse mem bad

theorem wasm_llvm_erasedSign (check : Nat → Wasm.LLVM.Sidecar → Bool)
    (sound : ∀ a ∈ [(4,false),(4,true)], ∀ h, check a.1 h = true → Ground.nonnegative a)
    (h : Wasm.LLVM.Sidecar) : check 4 h = false ∧
    (Wasm.LLVM.binary ⟨32,true⟩ 23 (.param 32 0) (.num 0)).isNone := by
  exact ⟨(Ground.erasedSign check sound h).2.2,by decide +kernel⟩

theorem wasm_loops_stride : Checks.Wasm.Loops.stride = true := by decide +kernel
theorem wasm_loops_latch : Checks.Wasm.Loops.latch = true := by decide +kernel
theorem wasm_loops_footprint : Checks.Wasm.Loops.footprint = true := by decide +kernel
theorem wasm_loops_midpoint : Checks.Wasm.Loops.midpoint = true := by decide +kernel
theorem wasm_loops_select : Checks.Wasm.Loops.select = true := by decide +kernel
theorem wasm_loops_packed : Checks.Wasm.Loops.packed = true := by decide +kernel

theorem wasm_loops_clobber {spec mode mem globals area t i}
    (ret : Wasm.State.control t = .returned vs) (bytes : t.store.memory = some ram)
    (outside : j < Wasm.LLVM.Loops.Area.base area ∨ area.base+area.size ≤ j)
    (changed : ram.read j ≠ Wasm.Memory.read mem j) :
    ¬ Wasm.LLVM.Loops.Goal spec mode mem globals area t i := by
  intro out
  obtain ⟨_,_,_,hit,same⟩ := Wasm.LLVM.Loops.caller out ret
  cases Option.some.inj (bytes.symm.trans hit)
  exact changed (same j outside)

theorem wasm_loops_sidecar {j : Wasm.LLVM.Loops.Job} {bs : Wasm.Bytes}
    {u : Wasm.LLVM.Loops.Subject} (mem : u ∈ j.units)
    (bad : (u.prove j.baseline bs).isSome = false) :
    ∀ hint, j.check bs hint = false := Wasm.LLVM.Loops.Job.refuse mem bad

theorem wasm_loops_erasedSign (check : Nat → Wasm.LLVM.Sidecar → Bool)
    (sound : ∀ a ∈ [(4,false),(4,true)], ∀ h, check a.1 h = true → Ground.nonnegative a)
    (h : Wasm.LLVM.Sidecar) : check 4 h = false ∧
    (Wasm.LLVM.Loops.predOp ⟨32,true⟩ 24 (.param 32 0) (.num 0)).isNone := by
  exact ⟨(Ground.erasedSign check sound h).2.2,by decide +kernel⟩

theorem wasm_optimized_bulk : Checks.Wasm.Optimized.bulk = true := by decide +kernel
theorem wasm_optimized_frames : Checks.Wasm.Optimized.frames = true := by decide +kernel
theorem wasm_optimized_shape : Checks.Wasm.Optimized.shape = true := by decide +kernel
theorem wasm_optimized_operands : Checks.Wasm.Optimized.operands = true := by decide +kernel
theorem wasm_optimized_grouping : Checks.Wasm.Optimized.grouping = true := by decide +kernel
theorem wasm_optimized_lanes : Checks.Wasm.Optimized.lanes = true := by decide +kernel
theorem wasm_optimized_pairs : Checks.Wasm.Optimized.pairs = true := by decide +kernel

theorem wasm_optimized_sidecar {j : Wasm.LLVM.Optimized.Job} {bs : Wasm.Bytes}
    {u : Wasm.LLVM.Optimized.Subject} (mem : u ∈ j.units)
    (bad : (u.prove j.baseline bs).isSome = false) :
    ∀ hint, j.check bs hint = false := Wasm.LLVM.Optimized.Job.refuse mem bad

theorem wasm_optimized_clobber {w : Wasm.LLVM.Optimized.Policy} {p i}
    {initial : Wasm.Instance} {v : Wasm.State} {vs}
    (outside : j < w.stack.low ∨ w.stack.top ≤ j)
    (ret : v.control = .returned vs)
    (changed : v.store.memory.bind (·.read j) ≠ initial.memory.bind (·.read j)) :
    ¬ Wasm.LLVM.Optimized.Matches p w initial v i :=
  fun r => changed (Wasm.LLVM.Optimized.caller r ret j outside)

section
open Oath.Wasm.LLVM.Fallback

theorem wasm_fallback_failure : Checks.Wasm.Fallback.failure = true := by decide +kernel

theorem wasm_fallback_staging {st : Stage}
    (dirty : st.entries ≠ [filename] ∨ st.hint ≠ none) : publish c k offer sent st = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨clean,empty,_⟩ := published ok
  exact dirty.elim (· clean) (· empty)

theorem wasm_fallback_receipt {st : Stage} {c : Consumer} {k : Ground.GroundGate.Key}
    (bad : st.artifact.digest ≠ c.digest st.artifact.file ∨ st.artifact.installation ≠ k.installation) :
    publish c k offer sent st = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,_,_,digest,contract⟩ := published ok
  exact bad.elim (· digest) (· contract)

theorem wasm_fallback_ledger {c : Consumer} {f s : Ground.Ledger.Batches}
    (bad : s ≠ f.map (List.filter (Ground.Ledger.declines (policy c offer))) ∨
      log ≠ f.flatten.map (Ground.Ledger.row (policy c offer))) :
    Ground.Ledger.deliver (policy c offer) f s log = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨⟨_,sent,rows⟩,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  exact bad.elim (· sent) (· rows)

end

section
open Oath.Wasm.Replay
variable {p q : Wasm.Replay.Pin} {reader : Reader} {kind : String} {w : Witness}
  {digest : Ground.GroundGate.Digest} {receipt : List Wasm.Bytes} {hint : Option Index}

theorem wasm_replay_source (bad : q.source ≠ p.source) :
    replay kind reader digest p q w receipt hint = false :=
  Checks.Wasm.Replay.substituted fun eq => bad (congrArg Wasm.Replay.Pin.source eq)

theorem wasm_replay_lock (bad : q.lock ≠ p.lock) :
    replay kind reader digest p q w receipt hint = false :=
  Checks.Wasm.Replay.substituted fun eq => bad (congrArg Wasm.Replay.Pin.lock eq)

theorem wasm_replay_original (bad : q.links.verified.original ≠ p.links.verified.original) :
    replay kind reader digest p q w receipt hint = false :=
  Checks.Wasm.Replay.substituted fun eq => bad (congrArg (fun x : Wasm.Replay.Pin => x.links.verified.original) eq)

theorem wasm_replay_release (bad : q.links.release ≠ p.links.release) :
    replay kind reader digest p q w receipt hint = false :=
  Checks.Wasm.Replay.substituted fun eq => bad (congrArg (fun x : Wasm.Replay.Pin => x.links.release) eq)

theorem wasm_replay_batch (bad : q.links.verified.requests ≠ p.links.verified.requests) :
    replay kind reader digest p q w receipt hint = false :=
  Checks.Wasm.Replay.substituted fun eq => bad (congrArg (fun x : Wasm.Replay.Pin => x.links.verified.requests) eq)

theorem wasm_replay_shift : Checks.Wasm.Replay.shift = true := by decide +kernel

theorem wasm_replay_unlinked (bad : p.links.valid p.source.target (octets p.symbol) p.widths = false) :
    replay kind reader digest p q w receipt hint = false :=
  Bool.eq_false_iff.mpr fun ok => Bool.false_ne_true (bad.symm.trans (Checks.Wasm.Replay.evidence ok).2)

theorem wasm_replay_plan (bad : permits p.name p.widths p.links.verified plans = false) :
    replay kind reader digest p q (.safety plans) receipt hint = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have proof := (Checks.Wasm.Replay.evidence ok).1
  unfold Authorized at proof
  cases h : p.lock <;> rw [h] at proof
  · exact Bool.false_ne_true (bad.symm.trans proof.1)
  · contradiction

theorem wasm_replay_graph {l : Lock} (selected : p.lock = some l)
    (bad : reader.decode l.statements proof = none) :
    replay kind reader digest p q (.graph proof) receipt hint = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have auth := (Checks.Wasm.Replay.evidence ok).1
  unfold Authorized at auth
  rw [selected] at auth
  obtain ⟨_,_,hit,_⟩ := auth
  rw [bad] at hit
  contradiction

theorem wasm_replay_file (bad : q.file ≠ p.file) :
    replay kind reader digest p q w receipt hint = false :=
  Checks.Wasm.Replay.substituted fun eq => bad (congrArg Wasm.Replay.Pin.file eq)

theorem wasm_replay_sidecar (bad : p.index ≠ some i) :
    replay kind reader digest p q w receipt (some i) = false :=
  Bool.eq_false_iff.mpr fun ok => bad ((replayed ok).2.2.1 i rfl)

theorem wasm_replay_cache (bad : receipt ≠ p.measure kind digest) :
    replay kind reader digest p q w receipt hint = false :=
  Bool.eq_false_iff.mpr fun ok => bad (replayed ok).1

theorem wasm_replay_compose
    (failed : Oath.Source.Compose.stage p.source p.links.verified.original [] = false ∨
      Oath.Source.Compose.stage p.web p.links.release.original [] = false) :
    Wasm.Replay.check composed reader digest p q w hint = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,_,_,proof,_⟩ := end_to_end ok
  have gate := (delivered (Bool.and_eq_true_iff.mp ok).2).1
  simp only [sourceGate,Bool.and_eq_true_iff] at gate
  obtain ⟨⟨⟨_,host⟩,web⟩,_⟩ := gate
  rcases failed with bad|bad
  · exact Bool.false_ne_true (bad.symm.trans (composed_sound host proof.square.original).1)
  · exact Bool.false_ne_true (bad.symm.trans (composed_sound web proof.square.before).1)

end

-- These checks quantify over the wire bytes. No additional program
-- executions, observation steps or embedded images enter `budget`.
section
open OathKernel Native GraphCheck
variable {s : NativeStatement} {actual : Subject} {fuel : Nat} {raw : OathKernel.Bytes}

theorem native_oms1 (tail : OathKernel.Bytes) :
    decodeNativeOKS1 ([79,77,83,1] ++ tail) = none := legacy_oms1_refused tail

theorem native_oks1 {pin : OathKernel.Replay.Pin}
    (changed : OathKernel.Replay.encodeStatement pin.statement ≠ some raw) :
    pin.check raw = false := OathKernel.Replay.mutated changed

theorem native_okp1_short {e : Evidence}
    (accepted : replayNativeOKP1 s actual fuel raw = some e) :
    replayNativeOKP1 s actual (e.state.batch.ticks - 1) raw = none := by
  obtain ⟨read,bound⟩ := replayNativeOKP1_exact_binding accepted
  exact native_okp1_short_budget_refused read bound.checked

theorem native_okc1_short {r : Cert.Report}
    (accepted : replayNativeOKC1 s actual fuel raw = some r) :
    ∃ c e, Cert.decode_cert raw = some c ∧ Codec.expand .D fuel c.compact = some e.inputs ∧
      Native.ExactBinding s actual fuel e ∧
      replayNativeOKC1 s actual (e.state.batch.ticks - 1) raw = none := by
  obtain ⟨c,e,read,_,expand,bound,_⟩ := replayNativeOKC1_exact_binding accepted
  exact ⟨c,e,read,expand,bound,native_okc1_short_budget_refused read expand bound.checked⟩

theorem native_zero :
    replayNativeOKP1 s actual 0 raw = none ∧ replayNativeOKC1 s actual 0 raw = none := by
  constructor <;> apply Native.refuse
  · intro _ ok
    have checked := (replayNativeOKP1_exact_binding ok).2.checked
    rw [zero_refused] at checked
    contradiction
  · intro _ ok
    obtain ⟨_,_,_,_,_,bound,_⟩ := replayNativeOKC1_exact_binding ok
    have checked := bound.checked
    rw [zero_refused] at checked
    contradiction

-- A re-sealed certificate with any nonzero mask is refused even when
-- the rest of the certificate decodes and the graph is closed.
theorem native_okc1_mask (forged : Cert.uint raw 13 8 ≠ 0) :
    replayNativeOKC1 s actual fuel raw = none := by
  apply Native.refuse
  intro _ ok
  obtain ⟨c,_,read,_,_,_,mask,_⟩ := replayNativeOKC1_exact_binding ok
  unfold Cert.decode_cert at read
  split at read
  · contradiction
  dsimp only at read
  split at read
  · contradiction
  split at read
  · cases read; exact forged mask
  contradiction

open OathKernel.Replay.Counter
variable {q : OathKernel.Replay.Counter.Request} {h : Record}

-- These changes survive decoding, including the checksum check.
theorem native_ocv1 (kind : q.format = .contract) (read : decodeOCV1 raw = some h)
    (changed : h.binding ≠ q.binding) : OathKernel.Replay.Counter.check q raw = false :=
  wrong_binding (by rw [kind]; exact read) changed

theorem native_ocv2 (kind : q.format = .scalar ts result) (read : decodeOCV2 raw = some h)
    (changed : (role q.format).hash (OathKernel.Replay.Counter.statement q h.expected) ≠ some h.claim) :
    OathKernel.Replay.Counter.check q raw = false :=
  forged_claim (by rw [kind]; exact read) (by rw [kind]; nofun) changed

theorem native_ocv3 (kind : q.format = .views result) (read : decodeOCV3 raw = some h)
    (changed : h.inputs ≠ q.inputs) : OathKernel.Replay.Counter.check q raw = false :=
  changed_header (h := h) (by rw [kind]; exact read) fun ok => changed (of_decide_eq_true ok).2.2.1

end
end Refusal

#print axioms Refusal.native_oms1
#print axioms Refusal.native_oks1
#print axioms Refusal.native_okp1_short
#print axioms Refusal.native_okc1_short
#print axioms Refusal.native_zero
#print axioms Refusal.native_okc1_mask
#print axioms Refusal.native_ocv1
#print axioms Refusal.native_ocv2
#print axioms Refusal.native_ocv3

#print axioms Refusal.generic_ocv_binding
#print axioms Refusal.generic_ocv_point
#print axioms Refusal.generic_ocv_observation
#print axioms Refusal.generic_ocv_attribution
#print axioms Refusal.generic_ocv_entry
#print axioms Refusal.generic_ocv_outside
#print axioms Refusal.generic_ocv_view_domain
#print axioms Refusal.generic_ocv_literal
#print axioms Refusal.refuse_entry
#print axioms Refusal.observation
#print axioms Refusal.mismatch
#print axioms Refusal.mismatchView
#print axioms Refusal.guard_refused
#print axioms Refusal.branch_refused
#print axioms Refusal.mul_refused
#print axioms Refusal.back_refused
#print axioms Refusal.rise_refused
#print axioms Refusal.field_refused
#print axioms Refusal.read_refused
#print axioms Refusal.call_refused
#print axioms Refusal.point_mismatch
#print axioms Refusal.rem_refused
#print axioms Refusal.store_refused
#print axioms Refusal.load_refused
#print axioms Refusal.index_refused
#print axioms Refusal.stale_refused
#print axioms Refusal.nest_refused
#print axioms Refusal.support_refused
#print axioms Refusal.edit_refused
#print axioms Refusal.projection_refused
#print axioms Refusal.batch_envelopes
#print axioms Refusal.batch_slot_ownership
#print axioms Refusal.batch_stale_wire
#print axioms Refusal.batch_valid
#print axioms Refusal.batch_hidden
#print axioms Refusal.batch_wrong_site
#print axioms Refusal.batch_spans
#print axioms Refusal.batch_mirror
#print axioms Refusal.batch_link
#print axioms Refusal.batch_shared
#print axioms Refusal.batch_project
#print axioms Refusal.batch_release_links
#print axioms Refusal.batch_release_covered
#print axioms Refusal.batch_release_wide
#print axioms Refusal.batch_release_refused
#print axioms Refusal.batch_release_pool
#print axioms Refusal.batch_release_extent
#print axioms Refusal.batch_release_denied
#print axioms Refusal.generic_midpoint
#print axioms Refusal.generic_words
#print axioms Refusal.generic_arrays
#print axioms Refusal.generic_views
#print axioms Refusal.generic_view_refusal
#print axioms Refusal.generic_immutable_trace
#print axioms Refusal.generic_immutable_refusal
#print axioms Refusal.generic_immutable_runs
#print axioms Refusal.generic_immutable_certificate
#print axioms Refusal.generic_immutable_swap
#print axioms Refusal.generic_immutable_extent
#print axioms Refusal.generic_immutable_wire
#print axioms Refusal.generic_immutable_total
#print axioms Refusal.generic_immutable_faults
#print axioms Refusal.generic_immutable_attribution
#print axioms Refusal.generic_immutable_outside
#print axioms Refusal.generic_vec
#print axioms Refusal.generic_storage_refusal
#print axioms Refusal.generic_sink_drop
#print axioms Refusal.generic_loans
#print axioms Refusal.generic_borrow
#print axioms Refusal.generic_fields
#print axioms Refusal.generic_variants
#print axioms Refusal.generic_baked
#print axioms Refusal.generic_text
#print axioms Refusal.generic_data_refusal
#print axioms Refusal.generic_helper
#print axioms Refusal.generic_nested
#print axioms Refusal.generic_blame
#print axioms Refusal.generic_call_refusal
#print axioms Refusal.generic_floats
#print axioms Refusal.generic_float_refusal
#print axioms Refusal.generic_simd
#print axioms Refusal.generic_simd_refusal
#print axioms Refusal.generic_certificate
#print axioms Refusal.generic_move_certificate
#print axioms Refusal.generic_inout_refusal
#print axioms Refusal.generic_clause_refusal
#print axioms Refusal.generic_branch_refusal
#print axioms Refusal.generic_frame_refusal
#print axioms Refusal.generic_role_refusal
#print axioms Refusal.generic_loop_certificate
#print axioms Refusal.generic_scan_certificate
#print axioms Refusal.generic_scan_refusal
#print axioms Refusal.generic_backedge_refusal
#print axioms Refusal.generic_stale_refusal
#print axioms Refusal.generic_extent_refusal
#print axioms Refusal.generic_store_refusal
#print axioms Refusal.generic_rank_refusal
#print axioms Refusal.generic_invariant_refusal
#print axioms Refusal.generic_recursive_certificate
#print axioms Refusal.generic_recursive_move
#print axioms Refusal.generic_recursive_rank
#print axioms Refusal.generic_recursive_blame
#print axioms Refusal.generic_recursive_target
#print axioms Refusal.generic_call_order
#print axioms Refusal.generic_call_rows
#print axioms Refusal.generic_bool_helpers
#print axioms Refusal.generic_argument_refusal
#print axioms Refusal.generic_recursive_sibling
#print axioms Refusal.generic_recursive_faults
#print axioms Refusal.generic_linked_helper
#print axioms Refusal.generic_restricted
#print axioms Refusal.generic_spec_selection
#print axioms Refusal.generic_spec_reference
#print axioms Refusal.generic_spec_domain
#print axioms Refusal.generic_spec_pin
#print axioms Refusal.generic_spec_admission
#print axioms Refusal.generic_spec_conventions
#print axioms Refusal.generic_spec_image
#print axioms Refusal.generic_spec_roles
#print axioms Refusal.generic_safety_predecessor
#print axioms Refusal.generic_safety_difference
#print axioms Refusal.generic_safety_width
#print axioms Refusal.generic_safety_signedness
#print axioms Refusal.generic_safety_guard
#print axioms Refusal.generic_switch_keys
#print axioms Refusal.generic_safety_transfer
#print axioms Refusal.generic_safety_stale
#print axioms Refusal.generic_safety_gap
#print axioms Refusal.generic_safety_alias
#print axioms Refusal.generic_safety_extent
#print axioms Refusal.generic_safety_boundary
#print axioms Refusal.generic_safety_resize_rows
#print axioms Refusal.generic_safety_array_rows
#print axioms Refusal.generic_safety_payload
#print axioms Refusal.generic_safety_transport
#print axioms Refusal.generic_safety_inactive
#print axioms Refusal.generic_safety_effects
#print axioms Refusal.generic_safety_third
#print axioms Refusal.generic_safety_successive
#print axioms Refusal.generic_safety_omission
#print axioms Refusal.generic_safety_maximum
#print axioms Refusal.generic_safety_consumer
#print axioms Refusal.generic_safety_reentry
#print axioms Refusal.ground_stutter
#print axioms Refusal.ground_prefix
#print axioms Refusal.ground_payload
#print axioms Refusal.ground_child
#print axioms Refusal.ground_profiles
#print axioms Refusal.ground_substitution
#print axioms Refusal.ground_missing
#print axioms Refusal.ground_role
#print axioms Refusal.ground_cross
#print axioms Refusal.ground_hidden_lowering
#print axioms Refusal.ground_hidden_sidecar
#print axioms Refusal.wasm_section
#print axioms Refusal.wasm_leb
#print axioms Refusal.wasm_shifted
#print axioms Refusal.wasm_call
#print axioms Refusal.wasm_indices
#print axioms Refusal.wasm_relaxed
#print axioms Refusal.wasm_stack
#print axioms Refusal.wasm_bounds
#print axioms Refusal.wasm_choices
#print axioms Refusal.wasm_payloads
#print axioms Refusal.wasm_record
#print axioms Refusal.wasm_reuse
#print axioms Refusal.wasm_branch_destination
#print axioms Refusal.wasm_scalar_code
#print axioms Refusal.wasm_recursive_call
#print axioms Refusal.wasm_dispatch_pc
#print axioms Refusal.wasm_frame_overlap
#print axioms Refusal.wasm_view_width
#print axioms Refusal.wasm_descriptor
#print axioms Refusal.wasm_load_offset
#print axioms Refusal.wasm_store_offset
#print axioms Refusal.wasm_memory_stride
#print axioms Refusal.wasm_load_width
#print axioms Refusal.wasm_heap_invalidated
#print axioms Refusal.wasm_heap_services
#print axioms Refusal.wasm_heap_overlap
#print axioms Refusal.wasm_heap_denied
#print axioms Refusal.wasm_heap_get
#print axioms Refusal.wasm_heap_set
#print axioms Refusal.wasm_heap_pop
#print axioms Refusal.wasm_heap_byte
#print axioms Refusal.wasm_heap_load
#print axioms Refusal.wasm_heap_store
#print axioms Refusal.wasm_heap_call
#print axioms Refusal.wasm_float_signal
#print axioms Refusal.wasm_float_elisions
#print axioms Refusal.wasm_float_opcode
#print axioms Refusal.wasm_float_copy
#print axioms Refusal.wasm_float_cast
#print axioms Refusal.wasm_float_neg
#print axioms Refusal.wasm_float_abs
#print axioms Refusal.wasm_float_select
#print axioms Refusal.wasm_float_order
#print axioms Refusal.wasm_float_lane
#print axioms Refusal.wasm_float_mask
#print axioms Refusal.wasm_float_relaxed
#print axioms Refusal.wasm_wrapper_bypass
#print axioms Refusal.wasm_wrapper_code
#print axioms Refusal.wasm_wrapper_origin
#print axioms Refusal.wasm_wrapper_function
#print axioms Refusal.wasm_wrapper_export
#print axioms Refusal.wasm_wrapper_write
#print axioms Refusal.wasm_wrapper_handler
#print axioms Refusal.wasm_wrapper_poison
#print axioms Refusal.wasm_complete_arithmetic
#print axioms Refusal.wasm_complete_branch
#print axioms Refusal.wasm_complete_memory
#print axioms Refusal.wasm_complete_view
#print axioms Refusal.wasm_complete_byte
#print axioms Refusal.wasm_complete_service
#print axioms Refusal.wasm_complete_scalar
#print axioms Refusal.wasm_complete_simd
#print axioms Refusal.wasm_complete_elision
#print axioms Refusal.wasm_complete_wrapper
#print axioms Refusal.wasm_complete_record
#print axioms Refusal.wasm_complete_reserved
#print axioms Refusal.wasm_complete_latch
#print axioms Refusal.wasm_complete_export
#print axioms Refusal.wasm_complete_sibling
#print axioms Refusal.wasm_llvm_arithmetic
#print axioms Refusal.wasm_llvm_condition
#print axioms Refusal.wasm_llvm_destination
#print axioms Refusal.wasm_llvm_arms
#print axioms Refusal.wasm_llvm_code
#print axioms Refusal.wasm_llvm_record
#print axioms Refusal.wasm_llvm_reserved
#print axioms Refusal.wasm_llvm_elisions
#print axioms Refusal.wasm_llvm_width
#print axioms Refusal.wasm_llvm_sidecar
#print axioms Refusal.wasm_llvm_erasedSign
#print axioms Refusal.wasm_loops_stride
#print axioms Refusal.wasm_loops_latch
#print axioms Refusal.wasm_loops_footprint
#print axioms Refusal.wasm_loops_midpoint
#print axioms Refusal.wasm_loops_select
#print axioms Refusal.wasm_loops_packed
#print axioms Refusal.wasm_loops_clobber
#print axioms Refusal.wasm_loops_sidecar
#print axioms Refusal.wasm_loops_erasedSign
#print axioms Refusal.wasm_optimized_bulk
#print axioms Refusal.wasm_optimized_frames
#print axioms Refusal.wasm_optimized_shape
#print axioms Refusal.wasm_optimized_operands
#print axioms Refusal.wasm_optimized_grouping
#print axioms Refusal.wasm_optimized_lanes
#print axioms Refusal.wasm_optimized_pairs
#print axioms Refusal.wasm_optimized_sidecar
#print axioms Refusal.wasm_optimized_clobber
#print axioms Refusal.wasm_fallback_failure
#print axioms Refusal.wasm_fallback_staging
#print axioms Refusal.wasm_fallback_receipt
#print axioms Refusal.wasm_fallback_ledger
#print axioms Refusal.wasm_replay_source
#print axioms Refusal.wasm_replay_lock
#print axioms Refusal.wasm_replay_original
#print axioms Refusal.wasm_replay_release
#print axioms Refusal.wasm_replay_batch
#print axioms Refusal.wasm_replay_shift
#print axioms Refusal.wasm_replay_unlinked
#print axioms Refusal.wasm_replay_plan
#print axioms Refusal.wasm_replay_graph
#print axioms Refusal.wasm_replay_file
#print axioms Refusal.wasm_replay_sidecar
#print axioms Refusal.wasm_replay_cache
#print axioms Refusal.wasm_replay_compose
#print axioms Refusal.cell_gap
#print axioms Refusal.visits_run
#print axioms Refusal.late_run
#print axioms Refusal.late_gap
#print axioms Refusal.export_uncovered
#print axioms Refusal.scalar_uncovered
#print axioms Refusal.entry_traps
#print axioms Refusal.release_refused
#print axioms Refusal.word_refusal
#print axioms Refusal.width_refused
#print axioms Refusal.mask_refused
#print axioms Refusal.arithmetic_refused
#print axioms Refusal.checked_refused
#print axioms Refusal.inferred_refused
#print axioms Refusal.andOr_refused
#print axioms Refusal.neighbor_refused
#print axioms Refusal.proved_refused
#print axioms Refusal.direct_refused
#print axioms Refusal.partial_refused
#print axioms Refusal.infinite_refused
#print axioms Refusal.interval_refused
#print axioms Refusal.total_refused
#print axioms Refusal.budget
#print axioms Refusal.x64_header
#print axioms Refusal.x64_segments
#print axioms Refusal.x64_exports
#print axioms Refusal.x64_relocations
#print axioms Refusal.x64_branch
#print axioms Refusal.x64_opcode
#print axioms Refusal.x64_truncation
#print axioms Refusal.x64_prefix
#print axioms Refusal.x64_overlap
#print axioms Refusal.x64_interior
#print axioms Refusal.x64_undefined
#print axioms Refusal.x64_permissions
#print axioms Refusal.x64_fetch
#print axioms Refusal.x64_exceptions
#print axioms Refusal.x64_clobber
#print axioms Refusal.x64_swapped
#print axioms Refusal.x64_indefinite
#print axioms Refusal.x64_neutral
#print axioms Refusal.x64_mxcsr
#print axioms Refusal.x64_mask
#print axioms Refusal.source_grouping
#print axioms Refusal.source_contract
#print axioms Refusal.source_token
#print axioms Refusal.source_escape
#print axioms Refusal.source_unclosed
#print axioms Refusal.source_trailing
#print axioms Refusal.source_syntax
#print axioms Refusal.source_prefix
#print axioms Refusal.source_defer
#print axioms Refusal.source_statement
#print axioms Refusal.source_default
#print axioms Refusal.source_heads
#print axioms Refusal.source_braces
#print axioms Refusal.source_self_pattern
#print axioms Refusal.source_binding
#print axioms Refusal.source_width
#print axioms Refusal.source_predicate
#print axioms Refusal.source_ownership
#print axioms Refusal.source_match_loan
#print axioms Refusal.source_match_slice
#print axioms Refusal.source_match_copy
#print axioms Refusal.source_match_fields
#print axioms Refusal.source_binary_loan
#print axioms Refusal.source_match_payload
#print axioms Refusal.source_let_payload
#print axioms Refusal.source_mask
#print axioms Refusal.source_identity_cast
#print axioms Refusal.source_reduce_add
#print axioms Refusal.source_simd_shape
#print axioms Refusal.source_private_fields
#print axioms Refusal.source_helpers
#print axioms Refusal.source_cycles
#print axioms Refusal.source_offsets
#print axioms Refusal.source_drops
#print axioms Refusal.source_authority
#print axioms Refusal.source_scalar_order
#print axioms Refusal.source_scalar_operator
#print axioms Refusal.source_scalar_cast
#print axioms Refusal.source_scalar_lazy
#print axioms Refusal.source_scalar_contracts
#print axioms Refusal.source_scalar_wire
#print axioms Refusal.source_control_arguments
#print axioms Refusal.source_control_continuation
#print axioms Refusal.source_control_ensures
#print axioms Refusal.source_control_targets
#print axioms Refusal.source_control_back_edge
#print axioms Refusal.source_control_wire
#print axioms Refusal.source_control_condition
#print axioms Refusal.source_control_joins
#print axioms Refusal.source_numeric_wire
#print axioms Refusal.source_numeric_mask
#print axioms Refusal.source_numeric_order
#print axioms Refusal.source_numeric_shift
#print axioms Refusal.source_numeric_cast
#print axioms Refusal.source_numeric_neutral
#print axioms Refusal.source_numeric_payload
#print axioms Refusal.source_aggregate_fields
#print axioms Refusal.source_aggregate_tag
#print axioms Refusal.source_aggregate_address
#print axioms Refusal.source_aggregate_bounds
#print axioms Refusal.source_aggregate_cleanup
#print axioms Refusal.source_aggregate_order
#print axioms Refusal.source_aggregate_wire
#print axioms Refusal.source_compose_sidecar
#print axioms Refusal.source_compose_substitution
#print axioms Refusal.source_compose_wire
#print axioms Refusal.source_compose_order
#print axioms Refusal.source_compose_cleanup
#print axioms Refusal.source_compose_latch
#print axioms Refusal.source_compose_back_edge
#print axioms Refusal.source_compose_neutral
#print axioms Refusal.x64_saved
#print axioms Refusal.x64_sentinel
#print axioms Refusal.x64_trap_code
#print axioms Refusal.x64_unwind
#print axioms Refusal.x64_probe
#print axioms Refusal.x64_offset
#print axioms Refusal.x64_wrong_code
#print axioms Refusal.x64_call_removed
#print axioms Refusal.x64_bad_frame
#print axioms Refusal.x64_regions
#print axioms Refusal.x64_guard_page
#print axioms Refusal.x64_descriptor
#print axioms Refusal.x64_low_word
#print axioms Refusal.x64_stride
#print axioms Refusal.x64_width
#print axioms Refusal.x64_displacement
#print axioms Refusal.x64_proof_gap
#print axioms Refusal.x64_after_drop
#print axioms Refusal.x64_retired
#print axioms Refusal.x64_missing
#print axioms Refusal.x64_unavailable
#print axioms Refusal.x64_static_chain
#print axioms Refusal.x64_collision
#print axioms Refusal.x64_heap_bounds
#print axioms Refusal.x64_empty_pop
#print axioms Refusal.x64_heap_store
#print axioms Refusal.x64_service_call
#print axioms Refusal.x64_elided
#print axioms Refusal.x64_quiet_copy
#print axioms Refusal.x64_reversed
#print axioms Refusal.x64_reassociated
#print axioms Refusal.x64_saturation
#print axioms Refusal.x64_float_opcode
#print axioms Refusal.x64_simd_opcode
#print axioms Refusal.x64_dso_code
#print axioms Refusal.x64_dso_type
#print axioms Refusal.x64_dso_writable
#print axioms Refusal.x64_dso_shift
#print axioms Refusal.x64_dso_zero
#print axioms Refusal.x64_dso_reserved
#print axioms Refusal.x64_dso_bypass
#print axioms Refusal.x64_dso_elision
#print axioms Refusal.x64_dso_active
#print axioms Refusal.x64_llvm_arithmetic
#print axioms Refusal.x64_llvm_flags
#print axioms Refusal.x64_llvm_partial
#print axioms Refusal.x64_llvm_reset
#print axioms Refusal.x64_llvm_sentinel
#print axioms Refusal.x64_llvm_dirty_bool
#print axioms Refusal.x64_llvm_boolean
#print axioms Refusal.x64_llvm_zero_getter
#print axioms Refusal.x64_llvm_jump
#print axioms Refusal.x64_loop_stride
#print axioms Refusal.x64_loop_latch
#print axioms Refusal.x64_loop_overshoot
#print axioms Refusal.x64_loop_flags
#print axioms Refusal.x64_loop_subtractions
#print axioms Refusal.x64_loop_split
#print axioms Refusal.x64_loop_footprint
#print axioms Refusal.x64_loop_sidecar
#print axioms Refusal.x64_loop_erased
#print axioms Refusal.x64_calls_registers
#print axioms Refusal.x64_calls_stack
#print axioms Refusal.x64_calls_second
#print axioms Refusal.x64_calls_controls
#print axioms Refusal.x64_calls_reductions
#print axioms Refusal.x64_calls_caller
#print axioms Refusal.x64_calls_mutation
#print axioms Refusal.ground_fallback_order
#print axioms Refusal.ground_fallback_failure
#print axioms Refusal.ground_fallback_substitution
#print axioms Refusal.ground_fallback_duplicate
#print axioms Refusal.ground_fallback_eof
#print axioms Refusal.x64_fallback_failed
#print axioms Refusal.x64_fallback_dirty
#print axioms Refusal.x64_fallback_byte
#print axioms Refusal.x64_fallback_sidecar
#print axioms Refusal.x64_replay_hidden
#print axioms Refusal.x64_replay_pin
#print axioms Refusal.x64_replay_batch
#print axioms Refusal.x64_replay_byte
#print axioms Refusal.x64_replay_witness
#print axioms Refusal.x64_replay_compose
#print axioms Refusal.x64_llvm_elision
#print axioms Refusal.x64_llvm_hint
#print axioms Refusal.x64_llvm_erased

open Lean in
run_cmd
  for thm in [``Refusal.batch_slot_ownership, ``Refusal.batch_stale_wire,
              ``Refusal.batch_envelopes, ``Refusal.batch_valid, ``Refusal.batch_hidden, ``Refusal.batch_wrong_site,
              ``Refusal.generic_ocv_binding, ``Refusal.generic_ocv_point, ``Refusal.generic_ocv_observation,
              ``Refusal.generic_ocv_attribution, ``Refusal.generic_ocv_entry, ``Refusal.generic_ocv_outside,
              ``Refusal.generic_ocv_view_domain, ``Refusal.generic_ocv_literal,
              ``Refusal.x64_header, ``Refusal.x64_segments, ``Refusal.x64_exports,
              ``Refusal.x64_relocations, ``Refusal.x64_branch,
              ``Refusal.x64_opcode, ``Refusal.x64_truncation, ``Refusal.x64_prefix,
              ``Refusal.x64_overlap, ``Refusal.x64_interior,
              ``Refusal.x64_undefined, ``Refusal.x64_permissions, ``Refusal.x64_fetch,
              ``Refusal.x64_exceptions, ``Refusal.x64_clobber,
              ``Refusal.x64_swapped, ``Refusal.x64_indefinite, ``Refusal.x64_neutral,
              ``Refusal.x64_mxcsr, ``Refusal.x64_mask,
              ``Refusal.source_grouping, ``Refusal.source_contract, ``Refusal.source_token,
              ``Refusal.source_escape, ``Refusal.source_unclosed, ``Refusal.source_trailing,
              ``Refusal.source_syntax,
              ``Refusal.source_prefix, ``Refusal.source_defer,
              ``Refusal.source_statement, ``Refusal.source_default,
              ``Refusal.source_heads, ``Refusal.source_braces,
              ``Refusal.source_self_pattern,
              ``Refusal.source_binding, ``Refusal.source_width, ``Refusal.source_predicate,
              ``Refusal.source_ownership, ``Refusal.source_helpers, ``Refusal.source_cycles,
              ``Refusal.source_match_loan, ``Refusal.source_binary_loan, ``Refusal.source_match_payload,
              ``Refusal.source_match_slice, ``Refusal.source_match_copy, ``Refusal.source_match_fields,
              ``Refusal.source_identity_cast, ``Refusal.source_reduce_add, ``Refusal.source_simd_shape,
              ``Refusal.source_let_payload, ``Refusal.source_mask, ``Refusal.source_private_fields,
              ``Refusal.source_offsets, ``Refusal.source_drops, ``Refusal.source_authority,
              ``Refusal.source_scalar_order, ``Refusal.source_scalar_operator,
              ``Refusal.source_scalar_cast, ``Refusal.source_scalar_lazy,
              ``Refusal.source_scalar_contracts, ``Refusal.source_scalar_wire,
              ``Refusal.source_control_arguments, ``Refusal.source_control_continuation,
              ``Refusal.source_control_ensures, ``Refusal.source_control_targets,
              ``Refusal.source_control_back_edge, ``Refusal.source_control_wire,
              ``Refusal.source_control_condition, ``Refusal.source_control_joins,
              ``Refusal.source_aggregate_fields, ``Refusal.source_aggregate_tag,
              ``Refusal.source_aggregate_address, ``Refusal.source_aggregate_bounds,
              ``Refusal.source_aggregate_cleanup, ``Refusal.source_aggregate_order, ``Refusal.source_aggregate_wire,
              ``Refusal.source_compose_sidecar, ``Refusal.source_compose_substitution,
              ``Refusal.source_compose_wire, ``Refusal.source_compose_order,
              ``Refusal.source_compose_cleanup, ``Refusal.source_compose_latch,
              ``Refusal.source_compose_back_edge, ``Refusal.source_compose_neutral,
              ``Refusal.x64_saved, ``Refusal.x64_sentinel, ``Refusal.x64_trap_code,
              ``Refusal.x64_unwind, ``Refusal.x64_probe,
              ``Refusal.x64_offset, ``Refusal.x64_wrong_code,
              ``Refusal.x64_call_removed, ``Refusal.x64_bad_frame,
              ``Refusal.x64_regions, ``Refusal.x64_guard_page,
              ``Refusal.x64_descriptor, ``Refusal.x64_low_word,
              ``Refusal.x64_stride, ``Refusal.x64_width,
              ``Refusal.x64_displacement, ``Refusal.x64_proof_gap,
              ``Refusal.x64_after_drop, ``Refusal.x64_retired, ``Refusal.x64_missing,
              ``Refusal.x64_unavailable, ``Refusal.x64_static_chain, ``Refusal.x64_collision,
              ``Refusal.x64_heap_bounds, ``Refusal.x64_empty_pop, ``Refusal.x64_heap_store,
              ``Refusal.x64_service_call,
              ``Refusal.x64_elided, ``Refusal.x64_quiet_copy, ``Refusal.x64_reversed,
              ``Refusal.x64_reassociated, ``Refusal.x64_saturation,
              ``Refusal.x64_float_opcode, ``Refusal.x64_simd_opcode,
              ``Refusal.x64_dso_code, ``Refusal.x64_dso_type, ``Refusal.x64_dso_writable,
              ``Refusal.x64_dso_shift, ``Refusal.x64_dso_zero, ``Refusal.x64_dso_bypass, ``Refusal.x64_dso_reserved,
              ``Refusal.x64_dso_elision, ``Refusal.x64_dso_active,
              ``Refusal.x64_calls_registers, ``Refusal.x64_calls_stack,
              ``Refusal.x64_calls_second, ``Refusal.x64_calls_controls,
              ``Refusal.x64_calls_reductions, ``Refusal.x64_calls_caller, ``Refusal.x64_calls_mutation,
              ``Refusal.ground_fallback_order, ``Refusal.ground_fallback_failure,
              ``Refusal.ground_fallback_substitution, ``Refusal.ground_fallback_duplicate,
              ``Refusal.ground_fallback_eof, ``Refusal.x64_fallback_failed,
              ``Refusal.x64_fallback_dirty, ``Refusal.x64_fallback_byte, ``Refusal.x64_fallback_sidecar,
              ``Refusal.x64_replay_hidden, ``Refusal.x64_replay_pin, ``Refusal.x64_replay_batch,
              ``Refusal.x64_replay_byte, ``Refusal.x64_replay_witness,
              ``Refusal.x64_replay_compose,
              ``Refusal.batch_spans, ``Refusal.batch_mirror, ``Refusal.batch_link,
              ``Refusal.batch_shared, ``Refusal.batch_project,
              ``Refusal.batch_release_links, ``Refusal.batch_release_covered, ``Refusal.batch_release_wide,
              ``Refusal.batch_release_refused, ``Refusal.batch_release_pool, ``Refusal.batch_release_extent,
              ``Refusal.batch_release_denied, ``Refusal.generic_midpoint, ``Refusal.generic_words,
              ``Refusal.generic_arrays, ``Refusal.generic_views, ``Refusal.generic_view_refusal,
              ``Refusal.generic_immutable_trace, ``Refusal.generic_immutable_refusal,
              ``Refusal.generic_immutable_runs, ``Refusal.generic_immutable_certificate,
              ``Refusal.generic_immutable_swap, ``Refusal.generic_immutable_extent,
              ``Refusal.generic_immutable_wire, ``Refusal.generic_immutable_total,
              ``Refusal.generic_immutable_faults,
              ``Refusal.generic_immutable_attribution, ``Refusal.generic_immutable_outside,
              ``Refusal.generic_vec, ``Refusal.generic_storage_refusal, ``Refusal.generic_sink_drop,
              ``Refusal.generic_loans, ``Refusal.generic_borrow, ``Refusal.generic_fields,
              ``Refusal.generic_variants, ``Refusal.generic_baked, ``Refusal.generic_text,
              ``Refusal.generic_data_refusal, ``Refusal.generic_helper, ``Refusal.generic_nested,
              ``Refusal.generic_blame, ``Refusal.generic_call_refusal,
              ``Refusal.generic_floats, ``Refusal.generic_float_refusal,
              ``Refusal.generic_simd, ``Refusal.generic_simd_refusal,
              ``Refusal.generic_move_certificate, ``Refusal.generic_inout_refusal,
              ``Refusal.generic_certificate, ``Refusal.generic_clause_refusal, ``Refusal.generic_branch_refusal,
              ``Refusal.generic_frame_refusal, ``Refusal.generic_role_refusal,
              ``Refusal.generic_loop_certificate, ``Refusal.generic_backedge_refusal,
              ``Refusal.generic_scan_certificate, ``Refusal.generic_scan_refusal,
              ``Refusal.generic_stale_refusal, ``Refusal.generic_extent_refusal, ``Refusal.generic_store_refusal,
              ``Refusal.generic_rank_refusal, ``Refusal.generic_invariant_refusal,
              ``Refusal.generic_recursive_certificate, ``Refusal.generic_recursive_move,
              ``Refusal.generic_recursive_rank, ``Refusal.generic_recursive_blame,
              ``Refusal.generic_recursive_target, ``Refusal.generic_recursive_sibling,
              ``Refusal.generic_call_order, ``Refusal.generic_call_rows,
              ``Refusal.generic_bool_helpers, ``Refusal.generic_argument_refusal,
              ``Refusal.generic_recursive_faults, ``Refusal.generic_linked_helper,
              ``Refusal.generic_restricted, ``Refusal.generic_spec_selection, ``Refusal.generic_spec_reference,
              ``Refusal.generic_spec_domain, ``Refusal.generic_spec_pin, ``Refusal.generic_spec_admission,
              ``Refusal.generic_spec_conventions, ``Refusal.generic_spec_image, ``Refusal.generic_spec_roles,
              ``Refusal.generic_safety_predecessor, ``Refusal.generic_safety_difference,
              ``Refusal.generic_safety_width, ``Refusal.generic_safety_signedness,
              ``Refusal.generic_safety_guard, ``Refusal.generic_safety_transfer, ``Refusal.generic_switch_keys,
              ``Refusal.generic_safety_stale, ``Refusal.generic_safety_gap,
              ``Refusal.generic_safety_alias, ``Refusal.generic_safety_extent,
              ``Refusal.generic_safety_boundary, ``Refusal.generic_safety_resize_rows,
              ``Refusal.generic_safety_array_rows, ``Refusal.generic_safety_payload,
              ``Refusal.generic_safety_transport, ``Refusal.generic_safety_inactive,
              ``Refusal.generic_safety_effects, ``Refusal.generic_safety_third,
              ``Refusal.generic_safety_successive, ``Refusal.generic_safety_omission,
              ``Refusal.generic_safety_maximum, ``Refusal.generic_safety_consumer,
              ``Refusal.ground_stutter, ``Refusal.ground_prefix, ``Refusal.ground_payload, ``Refusal.ground_child,
              ``Refusal.ground_profiles, ``Refusal.ground_substitution, ``Refusal.ground_missing,
              ``Refusal.ground_role, ``Refusal.ground_cross, ``Refusal.ground_hidden_lowering,
              ``Refusal.ground_hidden_sidecar,
              ``Refusal.wasm_section, ``Refusal.wasm_leb, ``Refusal.wasm_shifted,
              ``Refusal.wasm_call, ``Refusal.wasm_indices, ``Refusal.wasm_relaxed,
              ``Refusal.wasm_stack, ``Refusal.wasm_bounds, ``Refusal.wasm_choices, ``Refusal.wasm_payloads,
              ``Refusal.wasm_record, ``Refusal.wasm_reuse,
              ``Refusal.wasm_branch_destination, ``Refusal.wasm_scalar_code,
              ``Refusal.wasm_recursive_call, ``Refusal.wasm_dispatch_pc,
              ``Refusal.wasm_frame_overlap, ``Refusal.wasm_view_width, ``Refusal.wasm_descriptor,
              ``Refusal.wasm_load_offset, ``Refusal.wasm_store_offset,
              ``Refusal.wasm_memory_stride, ``Refusal.wasm_load_width,
              ``Refusal.wasm_heap_invalidated, ``Refusal.wasm_heap_services, ``Refusal.wasm_heap_overlap,
              ``Refusal.wasm_heap_denied, ``Refusal.wasm_heap_get, ``Refusal.wasm_heap_set,
              ``Refusal.wasm_heap_pop, ``Refusal.wasm_heap_byte, ``Refusal.wasm_heap_load,
              ``Refusal.wasm_heap_store, ``Refusal.wasm_heap_call,
              ``Refusal.wasm_float_signal, ``Refusal.wasm_float_elisions, ``Refusal.wasm_float_opcode,
              ``Refusal.wasm_float_copy, ``Refusal.wasm_float_cast, ``Refusal.wasm_float_neg,
              ``Refusal.wasm_float_abs, ``Refusal.wasm_float_select, ``Refusal.wasm_float_order,
              ``Refusal.wasm_float_lane, ``Refusal.wasm_float_mask, ``Refusal.wasm_float_relaxed,
              ``Refusal.wasm_wrapper_bypass, ``Refusal.wasm_wrapper_code, ``Refusal.wasm_wrapper_origin,
              ``Refusal.wasm_wrapper_function, ``Refusal.wasm_wrapper_export, ``Refusal.wasm_wrapper_write,
              ``Refusal.wasm_wrapper_handler, ``Refusal.wasm_wrapper_poison,
              ``Refusal.wasm_complete_arithmetic, ``Refusal.wasm_complete_branch,
              ``Refusal.wasm_complete_memory, ``Refusal.wasm_complete_view,
              ``Refusal.wasm_complete_byte, ``Refusal.wasm_complete_service,
              ``Refusal.wasm_complete_scalar, ``Refusal.wasm_complete_simd,
              ``Refusal.wasm_complete_elision, ``Refusal.wasm_complete_wrapper,
              ``Refusal.wasm_complete_record, ``Refusal.wasm_complete_reserved,
              ``Refusal.wasm_complete_latch, ``Refusal.wasm_complete_export,
              ``Refusal.wasm_complete_sibling,
              ``Refusal.wasm_loops_stride, ``Refusal.wasm_loops_latch, ``Refusal.wasm_loops_footprint,
              ``Refusal.wasm_loops_midpoint, ``Refusal.wasm_loops_select, ``Refusal.wasm_loops_packed,
              ``Refusal.wasm_loops_clobber, ``Refusal.wasm_loops_sidecar, ``Refusal.wasm_loops_erasedSign,
              ``Refusal.wasm_optimized_bulk, ``Refusal.wasm_optimized_frames, ``Refusal.wasm_optimized_shape,
              ``Refusal.wasm_optimized_operands, ``Refusal.wasm_optimized_grouping, ``Refusal.wasm_optimized_lanes,
              ``Refusal.wasm_optimized_pairs, ``Refusal.wasm_optimized_sidecar, ``Refusal.wasm_optimized_clobber,
              ``Refusal.wasm_fallback_failure, ``Refusal.wasm_fallback_staging,
              ``Refusal.wasm_fallback_receipt, ``Refusal.wasm_fallback_ledger,
              ``Refusal.wasm_replay_source, ``Refusal.wasm_replay_lock, ``Refusal.wasm_replay_original,
              ``Refusal.wasm_replay_release, ``Refusal.wasm_replay_batch, ``Refusal.wasm_replay_shift,
              ``Refusal.wasm_replay_unlinked, ``Refusal.wasm_replay_plan, ``Refusal.wasm_replay_graph,
              ``Refusal.wasm_replay_file, ``Refusal.wasm_replay_sidecar, ``Refusal.wasm_replay_cache,
              ``Refusal.wasm_replay_compose,
              ``Refusal.generic_safety_reentry] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
  for thm in [``Refusal.native_oms1, ``Refusal.native_oks1, ``Refusal.native_okp1_short,
              ``Refusal.native_okc1_short, ``Refusal.native_zero, ``Refusal.native_okc1_mask,
              ``Refusal.native_ocv1, ``Refusal.native_ocv2, ``Refusal.native_ocv3,
              ``Refusal.refuse_entry, ``Refusal.observation, ``Refusal.mismatch,
              ``Refusal.mismatchView, ``Refusal.guard_refused, ``Refusal.branch_refused,
              ``Refusal.mul_refused, ``Refusal.back_refused, ``Refusal.rise_refused,
              ``Refusal.field_refused, ``Refusal.read_refused, ``Refusal.call_refused,
              ``Refusal.point_mismatch, ``Refusal.rem_refused, ``Refusal.store_refused,
              ``Refusal.load_refused, ``Refusal.index_refused, ``Refusal.stale_refused,
              ``Refusal.support_refused, ``Refusal.edit_refused, ``Refusal.projection_refused, ``Refusal.cell_gap,
              ``Refusal.visits_run, ``Refusal.late_run, ``Refusal.late_gap, ``Refusal.export_uncovered,
              ``Refusal.scalar_uncovered, ``Refusal.entry_traps, ``Refusal.release_refused, ``Refusal.nest_refused,
              ``Refusal.word_refusal, ``Refusal.width_refused,
              ``Refusal.mask_refused, ``Refusal.arithmetic_refused, ``Refusal.checked_refused,
              ``Refusal.inferred_refused, ``Refusal.andOr_refused, ``Refusal.neighbor_refused,
              ``Refusal.proved_refused, ``Refusal.direct_refused, ``Refusal.partial_refused,
              ``Refusal.infinite_refused, ``Refusal.interval_refused, ``Refusal.total_refused,
              ``Refusal.budget] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do
        throwError "{thm} depends on forbidden axiom {ax}"
  Checks.AxiomAudit.check "Refusal.lean"
