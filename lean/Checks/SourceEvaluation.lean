import Checks.SourceAdmission
import Checks.X64FallbackExec

/- Run each spelling through source recovery. The live Linux lane also
   compiles exactly those functions with stock Blood and observes the
   return register and blood_last_trap_code on the calling thread. -/
namespace Checks.Source.Evaluation
open Oath.Source
open Admission (selection)
set_option backward.match.sparseCases false

private structure Trial where
  name : String
  i : Nat
  d : Nat
  bits : Nat
  code : Nat
  float : Bool := false
  deriving Repr

private def arguments (t : Trial) : List String :=
  [t.name,toString t.float.toNat,toString t.i,toString t.d,"0",toString t.i,"0","0","0","0"]

private def native (dir : System.FilePath) (text : String) (ts : List Trial) : IO Unit := do
  let pkg := dir / "pkg"
  let names := (ts.map Trial.name).eraseDups
  let symbols := String.intercalate "," (names.map fun s => s!"\"{s}\"")
  IO.FS.createDir pkg
  IO.FS.writeFile (pkg / "package.blood")
    s!"Package \{ name: \"sample\", toolchain: \"0.0.27\", ffi: Ffi \{ symbols: [{symbols}] } }\n"
  IO.FS.writeFile (pkg / "input.blood") text
  let file := dir / "sample.so"
  discard <| IO.Process.run {
    cmd := "blood",cwd := some pkg,env := #[("BLOOD_DB",some (dir / "db").toString)],
    args := #["build",".","--emit","cdylib","--release","--opt","3",
      "--target","x86_64-unknown-linux-gnu","-o",file.toString]}
  let app ← Checks.X64FallbackExec.probe dir
  let output ← IO.Process.run {cmd := app,args := (file.toString :: ts.flatMap arguments).toArray}
  let lines := output.trimAscii.toString.splitOn "\n"
  require "native observation count" (lines.length == ts.length)
  for (t,line) in ts.zip lines do
    let some [word,code] := (line.splitOn " ").mapM String.toNat? | throw (IO.userError line)
    let width := if t.float then 32 else 8
    require s!"native {repr t}: {line}" (code == t.code && (code != 0 || word % 2^width == t.bits))

-- Each row gives the contextual value and the explicitly suffixed value.
-- Include ties with either neighbor even, and decimals on both sides.
private def decimals : List (String × Nat × Nat) := [
  ("0.5000000298023223",0x3f000000,0x3f000000),
  ("0.5000000298023224",0x3f000000,0x3f000001),
  ("1.0000000596046447",0x3f800000,0x3f800000),
  ("1.000000059604644775390625",0x3f800000,0x3f800000),
  ("1.0000000596046448",0x3f800000,0x3f800001),
  ("-1.0000000596046448",0xbf800000,0xbf800001),
  ("1.0000001788139343",0x3f800002,0x3f800001),
  ("1.000000178813934326171875",0x3f800002,0x3f800002),
  ("1.0000001788139344",0x3f800002,0x3f800002),
  ("1e-45",1,1),("-1e-50",0x80000000,0x80000000),("-0.0",0x80000000,0x80000000),
  ("3.4028235e38",0x7f7fffff,0x7f7fffff)]

private def floats : List (String × String × Nat) := Id.run do
  let mut rows : List (String × String × Nat) := []
  for direct in [false,true] do
    let suffix := if direct then "f32" else ""
    for ((literal,a,b),j) in decimals.zipIdx do
      rows := (s!"decimal{j}_{suffix}",literal ++ suffix,if direct then b else a)::rows
    let body := s!"let w = x.trunc(); let f = x - w; if f >= 0.5000000298023224{suffix} \
      \{ w + 1.0 } else if f <= -0.5 \{ w - 1.0 } else \{ w }"
    rows := (s!"nearest_{suffix}",body,if direct then 0x40400000 else 0x40800000)::rows
  return ("infinite","x / 0.0",0x7f800000)::rows

-- Same index and divisor in every column. For a[1] = 9 and d = 3,
-- the right operand is 3. The other three inputs separate both faults.
private def operators : List (String × String × Nat) := [
  ("ordered","^",10),("plus","+",12),("minus","-",6),("times","*",27),("divide","/",3),
  ("remainder","%",0),("both","&",1),("either","|",11),("left","<<",72),("right",">>",1)]

private structure Example where
  name : String
  body : String
  result : Nat
  early : Bool := false
  mixed : Bool := true

private def places : List Example := Id.run do
  let start := "let a = [0u8; 4]; a[1] = 9; let n = 9u8; "
  let ops : List Example := operators.map fun (name,op,bits) =>
    Example.mk name s!"{start}a[i] {op} (n / d)" bits false true
  let nested := "let idx = [9u64, 1u64, 2u64, 3u64]; let a = [0u8; 4]; a[1] = 9; "
  return ops ++ [
    ⟨"vector","let a = Vec.filled(4,9u8); let n = 9u8; a[i] ^ (n / d)",10,false,false⟩,
    ⟨"pair",start ++ "let t = (a[i], n / d); t.0 ^ t.1",10,false,false⟩,
    ⟨"group",start ++ "let t = [a[i], n / d]; t[0] ^ t[1]",10,false,true⟩,
    ⟨"packet",start ++ "let t = Both {first:a[i], second:n / d}; t.first ^ t.second",10,false,false⟩,
    ⟨"binding",start ++ "let v = a[i]; v ^ (n / d)",10,true,true⟩,
    ⟨"mutation",start ++ "a[i] ^ {a[1] = 7; n / d}",10,true,true⟩,
    ⟨"reversed",start ++ "(n / d) ^ a[i]",10,false,true⟩,
    ⟨"store",start ++ "a[i] = n / d; a[i]",3,false,true⟩,
    ⟨"string_byte","let a = \"abcd\"; a.byte(i) ^ (9u8 / d)",97,true,false⟩,
    ⟨"index_first",start ++ "a[i + 1] ^ (n / d)",3,false,true⟩,
    -- Calls load each argument before the next, including a dot receiver.
    ⟨"call_array",start ++ "take_u8(a[i], 9u8 / d)",10,true,true⟩,
    ⟨"call_vec","let a = Vec.filled(4, 9u8); take_u8(a[i], 9u8 / d)",10,true,false⟩,
    ⟨"call_middle",start ++ "take3(1u8, a[i], 9u8 / d)",11,true,true⟩,
    ⟨"wrap_add",start ++ "a[i].wrapping_add(n / d)",12,true,true⟩,
    ⟨"wrap_sub",start ++ "a[i].wrapping_sub(n / d)",6,true,true⟩,
    ⟨"wrap_mul",start ++ "a[i].wrapping_mul(n / d)",27,true,true⟩,
    ⟨"fill_count","let a = [4u64; 4]; let v = Vec.filled(a[i], 9u8 / d); v[0]",3,true,false⟩,
    -- Bare nested places stay pending. Computing an index, writing to
    -- either owner or evaluating an assignment target forces a read.
    ⟨"nested",nested ++ "a[idx[i]] ^ (9u8 / d)",10,false,true⟩,
    ⟨"nested_vec","let idx = Vec.filled(4, 9u64); idx[1] = 1; let a = [0u8; 4]; \
      a[1] = 9; a[idx[i]] ^ (9u8 / d)",10,false,false⟩,
    ⟨"compound",nested ++ "a[idx[i] + 0] ^ (9u8 / d)",10,true,true⟩,
    ⟨"write_inner",nested ++ "a[idx[i]] ^ { idx[1] = 2; 9u8 / d }",10,true,true⟩,
    ⟨"write_outer",nested ++ "a[idx[i]] ^ { a[1] = 7; 9u8 / d }",10,true,true⟩,
    ⟨"nested_store",nested ++ "a[idx[i]] = 9u8 / d; a[1]",3,true,true⟩,
    -- Braces alone preserve both pending loads and the local supplying
    -- their index. A statement before the tail creates a real scope.
    ⟨"group_load",start ++ "{ a[i] } ^ (9u8 / d)",10,false,true⟩,
    ⟨"group_chain",nested ++ "{ a[idx[i]] } ^ (9u8 / d)",10,false,true⟩,
    ⟨"group_inner",nested ++ "a[{ idx[i] }] ^ (9u8 / d)",10,false,true⟩,
    ⟨"group_tuple",start ++ "let t = ({ a[i] }, 9u8 / d); t.0 ^ t.1",10,false,false⟩,
    ⟨"group_array",start ++ "let t = [{ a[i] }, 9u8 / d]; t[0] ^ t[1]",10,false,true⟩,
    ⟨"group_record",start ++ "let t = Both { first: { a[i] }, second: 9u8 / d }; \
      t.first ^ t.second",10,false,false⟩,
    ⟨"group_local",start ++ "let j = i; a[{ j }] ^ { j = 2; 9u8 / d }",10,true,true⟩,
    ⟨"group_leaf",nested ++ "let j = i; a[idx[{ j }]] ^ { j = 2; 9u8 / d }",10,true,true⟩,
    ⟨"scoped",start ++ "{ let _ = 1u8; a[i] } ^ (9u8 / d)",10,true,true⟩,
    -- Whole-value reads can invalidate an earlier operand even for
    -- Copy types and even when the branch containing the read is untaken.
    ⟨"copy_array",start ++ "a[i] ^ { let b = a; 9u8 / d }",10,true,true⟩,
    ⟨"copy_inner",nested ++ "a[idx[i]] ^ { let b = idx; 9u8 / d }",10,true,true⟩,
    ⟨"copy_outer",nested ++ "a[idx[i]] ^ { let b = a; 9u8 / d }",10,true,true⟩,
    ⟨"copy_record",start ++ "let s = Pair64 {first:i, second:0}; \
      a[s.first] ^ { let t = s; 9u8 / d }",10,true,false⟩,
    ⟨"copy_tuple",start ++ "let s = (i, 0u64); a[s.0] ^ { let t = s; 9u8 / d }",10,true,false⟩,
    ⟨"copy_branch",start ++ "a[i] ^ { if d == 99 { let b = a; return b[0] }; 9u8 / d }",10,true,true⟩,
    ⟨"copy_assign",start ++ "let b = [0u8; 4]; a[i] ^ { b = a; 9u8 / d }",10,true,true⟩,
    ⟨"into_tuple",start ++ "a[i] ^ { let t = (a, 1u8); 9u8 / d }",10,true,false⟩,
    ⟨"into_record",start ++ "a[i] ^ { let w = Wrap { arr: a }; 9u8 / d }",10,true,false⟩,
    ⟨"into_variant",start ++ "a[i] ^ { let w: Choice = .Items(a); 9u8 / d }",10,true,false⟩,
    ⟨"tuple_copy",start ++ "let t = (a[i], { let b = a; 9u8 / d }); t.0 ^ t.1",10,true,false⟩,
    ⟨"record_copy",start ++ "let t = Both { second: a[i], first: { let b = a; 9u8 / d } }; \
      t.first ^ t.second",10,true,false⟩,
    -- Reading a scalar or lending a sequence leaves the place pending.
    ⟨"read_element",start ++ "a[i] ^ { let v = a[1]; 9u8 / d }",10,false,true⟩,
    ⟨"read_scalar",start ++ "let j = i; a[j] ^ { let k = j; 9u8 / d }",10,false,true⟩,
    ⟨"read_len",start ++ "a[i] ^ { let l = a.len; 9u8 / d }",10,false,true⟩,
    ⟨"call_len",start ++ "a[i] ^ { let l = a.len(); 9u8 / d }",10,false,true⟩,
    ⟨"vec_len","let a = Vec.filled(4,9u8); a[i] ^ { let l = a.len(); 9u8 / d }",10,false,false⟩,
    ⟨"view_arg",start ++ "borrowed(i, d, a)",10,false,true⟩]

private def program : String := Id.run do
  let mut text := "namespace sample\npub struct Both { first:u8, second:u8 }\n\
    @derive(Copy)\nstruct Pair64 { first:u64, second:u64 }\nstruct Wrap { arr:[u8;4] }\n\
    enum Choice { Empty, Items([u8;4]) }\n\
    fn take_arr(a:[u8;4], x:u8)->u8 { a[0] ^ x }\n\
    fn borrowed(i:u64, d:u8, a:[u8;4])->u8 { a[i] ^ take_arr(a, 9u8 / d) }\n\
    fn take_u8(x:u8,y:u8)->u8 { x ^ y }\nfn take3(x:u8,y:u8,z:u8)->u8 { x ^ y ^ z }\n"
  for (name,body,_) in floats do
    text := s!"{text}@export(\"{name}\")\npub fn {name}(x:f32)->f32 \{ {body} }\n"
  for p in places do
    text := s!"{text}@export(\"{p.name}\")\npub fn {p.name}(i:u64,d:u8)->u8 \{ {p.body} }\n"
  return text

private def observe : Nat → Aggregate.State → Option (Nat × Nat × Option Nat)
  | _,.stop (.returned (.word v)) => some (v,0,none)
  | _,.stop (.trap _ k o) => some (0,k+1,o)
  | n+1,s@(.run ..) => (Aggregate.step .contract s).bind (observe n)
  | _,_ => none

private def runPlace (s : Selection) (mixed : Bool) (ts : List Trial) (arrayParam : Bool) : IO Unit := do
  let r := if mixed then resolve s else Aggregate.elaborateSource s
  let some r := r | throw (IO.userError s!"place resolution {mixed} {repr ts.head?}")
  let ids := r.program.types.zipIdx.map fun (_,i) => (i,i)
  let read := if mixed then Aggregate.mixedSource else Aggregate.source
  let some db := read s r.program ids | throw (IO.userError s!"place recovery {mixed} {repr ts.head?}")
  let some f := db.lookup s.entry | throw (IO.userError "place entry")
  -- The native wrapper supplies the fixed array by view. Start the same
  -- function with its slice representation and check entry to take_arr.
  let callees : List (Symbol × Aggregate.Callee) := db.tail.zipIdx.map fun ((key,g),i) =>
    let args : List Oath.BIR.Generic.Input := if arrayParam then [.slice 8 (some 4),.leaf (.word 8)]
      else List.replicate g.params (.leaf (.word 8))
    (key,⟨i+1,args,8⟩)
  let flow := Aggregate.startFlow db callees f
  for t in ts do
    let x : Aggregate.Inputs := fun j => if arrayParam && j == 2 then .slice 8 [0,9,0,0]
      else .word (if j == 0 then t.i else t.d)
    let result := observe 128 (.run 0 x [] [] flow)
    require s!"place {repr t} mixed={mixed}: {result}" (result.any fun (v,code,origin) =>
      code == t.code && v == t.bits && (t.name != "ordered" ||
        origin == (if code == 2 then some 15 else if code == 4 then some 12 else none)))

private def evaluate (text : String) : IO (List Trial) := do
  let mut rows : List Trial := []
  for (name,_,bits) in floats do
    let some f := Numeric.source (selection text name) | throw (IO.userError name)
    let x : Numeric.Inputs := fun _ _ => 0x40600000
    let some (.returned (.word v)) := f.body.canonical .contract {inputs := x}
      | throw (IO.userError name)
    require s!"numeric {name}: {v}, expected {bits}" (v == bits)
    rows := ⟨name,0x40600000,0,bits,0,true⟩::rows
  for p in places do
    let arrayParam := p.name == "view_arg"
    let s := selection text (if arrayParam then "borrowed" else p.name)
    let ts : List Trial := [⟨p.name,4,0,0,if p.early then 4 else 2,false⟩,
      ⟨p.name,1,0,0,2,false⟩,⟨p.name,4,3,0,4,false⟩,⟨p.name,1,3,p.result,0,false⟩]
    let ts := if p.name == "index_first" then ⟨p.name,2^64-1,0,0,1,false⟩::ts else ts
    -- idx[0] succeeds, but its result is out of bounds for a.
    let chains := ["nested","nested_vec","group_chain","group_inner","group_leaf","copy_inner","copy_outer"]
    let ts := if chains.contains p.name then
      ⟨p.name,0,0,0,if p.early then 4 else 2,false⟩::⟨p.name,0,3,0,4,false⟩::ts else ts
    -- In the direct form j = 0 names a valid element, unlike idx[0].
    let ts := if p.name == "group_local" then ⟨p.name,0,0,0,2,false⟩::ts else ts
    let ts := if p.name == "copy_branch" then
      ⟨p.name,1,99,0,0,false⟩::⟨p.name,4,99,0,4,false⟩::ts else ts
    runPlace s false ts arrayParam
    if p.mixed then runPlace s true ts arrayParam
    rows := ts ++ rows
  return rows

private def thresholds (dir : System.FilePath) (cmd : Option String) : IO Unit := do
  let src ← IO.FS.readFile "Checks/source/numeric/values.blood"
  let wire ← faultBytes "source/numeric/nearest"
  require "nearest threshold byte" (wire[547]? == some 128)
  let high := wire.set 547 129
  for (spelling,want,other) in [("0.5000000298023224",wire,high),("0.5000000298023224f32",high,wire)] do
    let text := src.replace "f >= 0.5" s!"f >= {spelling}"
    let s := selection text "nearest" "numbers"
    for (w,ok) in [(want,true),(other,false)] do
      require s!"threshold {spelling}: {ok}" (Numeric.check s w == ok && Compose.stage s w [] == ok &&
        Compose.release s ⟨w,w,[]⟩ == ok)
    if let some bin := cmd then
      let file := dir / "nearest.blood"
      let out := dir / spelling
      IO.FS.writeFile file text
      discard <| IO.Process.run {
        cmd := bin,args := #["goals",file.toString,"numbers.nearest","--safety","--json","--plan-out",out.toString]}
      let emitted ← IO.FS.readBinFile (out / "original.bir")
      require s!"live threshold {spelling}" (emitted.data.toList.map UInt8.toNat == want)

private def order (dir : System.FilePath) (cmd : Option String) : IO Unit := do
  let original ← IO.FS.readFile "Checks/source/memory.blood"
  let text := original.replace "let n = a[i]\n    n / d" "let n = 9u8\n    a[i] ^ (n / d)"
  let s := selection text "ordered" "memory"
  let wire ← faultBytes "source/memory/ordered"
  let some m := Oath.BIR.Generic.V31.decodeModule wire | throw (IO.userError "ordered link")
  let some (.aggregate ls arity t) := Compose.recover s m .aggregate
    | throw (IO.userError "ordered layout")
  -- Construct two instruction sequences on the same layout. Only the
  -- order changes. The compiler report is checked separately below.
  let load := Oath.BIR.Generic.Action.guard (.load 7 2 6 ⟨8,.owned 4⟩) .checked
  let div := Oath.BIR.Generic.Action.guard (.arithmetic 8 ⟨8,false⟩ .div 4 9) .checked
  for early in [false,true] do
    let gap : List (Nat × Oath.BIR.Generic.Action) :=
      if early then [(12,load),(15,div)] else [(15,div),(12,load)]
    let rows : List (Nat × Oath.BIR.Generic.Action) :=
      [(14,.copy (.reg 6) (.slot 0) false),(17,.copy (.reg 9) (.slot 1) false)] ++ gap ++
      [(11,.binary 10 ⟨8,false⟩ 11 7 8),(11,.ret 10)]
    let code := m.image.code.map fun (k,i) => (k,Id.run do
      if k.block == 1 && k.pc >= 6 then
        if let some (o,a) := rows[k.pc-6]? then return {i with action := a,origin := some o}
      return i)
    require s!"load before division: {early}"
      (Aggregate.validates {ls.context m with code} m.entry arity t == !early)
  if let some bin := cmd then
    let path := dir / "memory.blood"
    IO.FS.writeFile path text
    let res ← IO.Process.output {
      cmd := bin,args := #["goals",path.toString,"memory.ordered","--safety","--json"]}
    let j ← IO.ofExcept (Lean.Json.parse res.stdout)
    let safety ← IO.ofExcept (j.getObjVal? "safety")
    let remaining ← IO.ofExcept (safety.getObjValAs? (List Lean.Json) "remaining")
    let ops ← IO.ofExcept <| remaining.mapM fun row => do
      let site ← row.getObjVal? "site"
      return (← row.getObjValAs? String "operation",← site.getObjValAs? Nat "instruction")
    require "live first fault ordering" (res.exitCode == 2 && ops == [("IntDivChecked",10),("LoadPlace",12)])

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let dir ← IO.FS.realPath dir
  let live := (← IO.getEnv "OATH_X64_LLVM") == some "1"
  let path : System.FilePath := "../build/bin/blood-oath"
  let cmd ← match ← IO.getEnv "OATH_BLOOD" with
    | some bin => pure (some bin)
    | none => pure (if ← path.pathExists then some path.toString else none)
  Admission.tests dir live cmd
  let ts ← evaluate program
  if live then native dir program ts
  thresholds dir cmd
  order dir cmd
  IO.println s!"Checked source admission, contracts and {ts.length} source executions, native: {live}, live links: {cmd.isSome}"

end Checks.Source.Evaluation
