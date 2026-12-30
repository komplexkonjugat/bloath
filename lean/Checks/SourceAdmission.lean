import Checks.Runner
import Checks.Translator
import Oath.Source
import Lean.Data.Json

/- Source admission is independent of route selection. In the live lane,
   ask stock Blood to check the same source, including the diagnostic
   class: a missing compiler or unrelated load error cannot count. -/
namespace Checks.Source.Admission
open Oath.Source
set_option backward.match.sparseCases false

def selection (text name : String) (ns := "sample") : Selection :=
  ⟨.linux64,⟨[],[bytes ns,bytes name]⟩,[],[("input.blood",bytes text)]⟩

private def stock (dir : System.FilePath) (text diagnostic : String) : IO Unit := do
  let pkg := dir / "check"
  IO.FS.writeFile (pkg / "input.blood") text
  let r ← IO.Process.output {
    cmd := "blood",cwd := some pkg,args := #["check",".","--json"],
    env := #[("BLOOD_DB",some (dir / "check-db").toString)]}
  let j ← IO.ofExcept (Lean.Json.parse r.stdout)
  let ok ← IO.ofExcept (j.getObjValAs? Bool "ok")
  let ds ← IO.ofExcept (j.getObjValAs? (List String) "diagnostics")
  require s!"stock admission {text}: expected {diagnostic}, got {ds} {r.stderr}"
    (if diagnostic.isEmpty then r.exitCode == 0 && ok
     else r.exitCode == 1 && !ok && ds.any (·.contains s!"rejected {diagnostic}"))

private def admission (dir : System.FilePath) (live : Bool) : IO Unit := do
  IO.FS.createDir (dir / "check")
  IO.FS.writeFile (dir / "check/package.blood") "Package { name: \"sample\" }\n"
  let check := fun (src diagnostic : String) => do
    let text := s!"namespace sample\n{src}\n"
    let s := selection text "f"
    require s!"admission: {src}" ((resolve s).isSome == diagnostic.isEmpty)
    if !diagnostic.isEmpty then
      require s!"route bypass: {src}" ((Scalar.source s).isNone && (Control.source s).isNone &&
        (Numeric.source s).isNone && (Aggregate.elaborateSource s).isNone)
    if live then stock dir text diagnostic
  for (ty,lit) in [("f32","1e39"),("f32","1e39f32"),("f64","1e400"),("f64","1e400f64")] do
    check s!"pub fn f(x:{ty})->{ty} \{ {lit} }" "literal_out_of_range"
  for (ty,lit) in [("f32","3.4028235e38"),("f64","1.7976931348623157e308"),
      ("f32","1e-50"),("f64","1e-400"),("f32","x / 0.0")] do
    check s!"pub fn f(x:{ty})->{ty} \{ {lit} }" ""
  check "type Byte = u8\npub fn f(x:Byte)->u8{x}" "unsupported_type"
  check "type Byte = u8\npub fn f(x:u8)->u8{x}" "unsupported_type"
  let diff := "fn diff(x:u8,y:u8)->u8{x-y}\npub fn f(a:u8,y:u8)->u8"
  check (diff ++ "{diff(a,y)}") ""
  check (diff ++ "{diff(x:a,y:y)}") "argument_arity_mismatch"
  check (diff ++ "{diff(a,y:y)}") "unsupported_type"
  check "pub fn f(x:u8)->u8 ensures x < 100 {x}" "syntax_error"
  check "pub fn f(x:u8)->u8 ensures { _ => x < 100 } {x}" ""
  let id := "pub fn f(x:u8)->u8{x}"
  for attr in ["@cold\n@cold","@inline(never)\n@inline(always)","@cold\n@inline",
      "@inline(never)\n@cold","@export(\"one\")\n@export(\"two\")"] do
    check s!"{attr}\n{id}" "duplicate_definition"
  for name in ["ab-c","main","environ","memory","__blood_private","malloc","blood_rt_pool_entry"] do
    check s!"@export(\"{name}\")\n{id}" "extern_signature"
  for attr in ["@cold","@inline","@inline(always)","@inline(never)","@export(\"blood_rt_custom\")"] do
    check s!"{attr}\n{id}" ""
  require "oath frontend marker" (resolve (selection s!"namespace sample\n@oath\n{id}" "f")).isSome
  check "pub fn f(@unused x:u8)->u8{x}" "unbound_name"
  let record := "pub struct T { x:u8 }\npub fn f(t:T)->u8{t.x}"
  check s!"@derive(Eq,Eq)\n{record}" "duplicate_definition"
  check s!"@derive(Copy,Copy)\n{record}" "derive_attr"
  check s!"@derive(Eq,Copy)\n{record}" ""
  for body in ["1u8 / 0u8","x / 0","x % 0","x / (3u8 - 3)","x % 0x00u8"] do
    check s!"pub fn f(x:u8)->u8 \{ {body} }" "invalid_operator"
  check "pub fn f(x:u8)->u8 { let _ = 1u8 / 0u8; x }" "invalid_operator"
  for rhs in ["1u16 >> 2u8","1u16 >> (1u8 + 1)","1u16 >> ~254u8"] do
    check s!"pub fn f(x:u16)->u16 \{ x / ({rhs}) }" "invalid_operator"
  for (body,kind) in [("x / 1u16.wrapping_sub(1)",1),("let y = 0u16; x / y",1),
      ("x / (1u16 >> 16u8)",2)] do
    let src := s!"pub fn f(x:u16)->u16 \{ {body} }"
    check src ""
    let some f := Scalar.source (selection s!"namespace sample\n{src}" "f")
      | throw (IO.userError src)
    require s!"dynamic divisor {src}" (f.eval .contract (fun _ => 9) == some (.trap kind))
  for op in ["/","%"] do
    check s!"pub fn f(x:u8)->u8 \{ let y = x; y {op}= 0; y }" "invalid_operator"
    check s!"pub fn f(x:u8)->u8 \{ x {op} 3 }" ""
    let src := s!"pub fn f(x:u8,d:u8)->u8 \{ x {op} d }"
    check src ""
    let some f := Scalar.source (selection s!"namespace sample\n{src}" "f")
      | throw (IO.userError src)
    require "dynamic zero divisor" (f.eval .contract (fun i => if i == 0 then 9 else 0) == some (.trap 1))
  for (w,hex) in [(8,"0x80"),(16,"0x8000"),(32,"0x80000000"),(64,"0x8000000000000000")] do
    let top := 2^(w-1)
    for magnitude in [toString top,hex] do
      let head := s!"pub fn f(x:i{w})->i{w}"
      let src := s!"{head} \{ -{magnitude}i{w} }"
      check src ""
      check s!"{head} \{ {magnitude}i{w} }" "syntax_error"
      let some f := Scalar.source (selection s!"namespace sample\n{src}" "f")
        | throw (IO.userError src)
      require s!"minimum {src}" (f.eval .contract (fun _ => 0) == some (.returned top))

-- Both declarations must validate against the same linked report.
private def contracts (dir : System.FilePath) (cmd : Option String) : IO Unit := do
  let original ← IO.FS.readFile "Checks/source/scalars.blood"
  let before := "requires x != 0\n    ensures { r => r < 100 }"
  let after := "ensures { r => r < 100 }\n    requires x != 0"
  let reordered := original.replace before after
  require "gate clause edit" (original != reordered)
  let wire ← faultBytes "source/gate"
  let some m := Oath.BIR.Generic.V31.decodeModule wire | throw (IO.userError "gate link")
  for text in [original,reordered] do
    let s := selection text "gate" "scalar"
    for r in [Compose.Route.scalar,.control,.numeric,.integer] do
      require s!"gate {repr r}" ((Compose.recover s m r).any (Compose.validates m))
    require "gate stage and release" (Compose.stage s wire [] && Compose.release s ⟨wire,wire,[]⟩)
    if let some bin := cmd then
      let file := dir / "gate.blood"
      IO.FS.writeFile file text
      let res ← IO.Process.output {cmd := bin,args := #["refute",file.toString,"scalar.gate","--json"]}
      let report ← IO.ofExcept (Lean.Json.parse res.stdout)
      let bir ← IO.ofExcept (report.getObjValAs? String "bir")
      -- Only the compiler digest is compared. The installed report
      -- reader can separately decline noncanonical clause order.
      require s!"live gate digest: {res.stderr}" ((res.exitCode == 1 || res.exitCode == 2) &&
        bir == "f3747f42896d0e85b4cb18e6e5a262d05484937a15ef257cdbca6f3c9136c01a")
  let pre := "requires x != 0 requires x < 128"
  let post := "ensures { r => r < 200 } ensures { y => y == x }"
  let head := "namespace sample\npub fn f(x:u8)->u8"
  let a := selection s!"{head} {pre} {post} \{ x }" "f"
  let b := selection s!"{head} {post} {pre} \{ x }" "f"
  let some p := resolve a | throw (IO.userError "contract grouping")
  require "stable clause order" ((resolve b).any (fun r => r.program == p.program))

def tests (dir : System.FilePath) (live : Bool) (cmd : Option String) : IO Unit := do
  admission dir live
  contracts dir cmd

end Checks.Source.Admission
