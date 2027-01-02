import Checks.Support
import Checks.SourceResolution
import Oath.Source

/- Run on the checkout's source bytes. Include descriptors and test
   files; neither is an excuse to stop at the last recognized function. -/
namespace Checks.Source
open Oath.Source

private def midpointShape (items : List Top) : Bool := items.any fun item => Id.run do
  let .decl ⟨attrs,_,[name],.function f⟩ := item | return false
  let [.requires (.binary lt _ _), .ensures (some r) _, .ensures (some s) _] := f.contracts
    | return false
  let .block [.binary plus (.name lo) (.binary div (.binary sub (.name hi) (.name lo')) (.literal two))]
    := f.body | return false
  return name == bytes "midpoint" && attrs.any (·.path == [bytes "oath"]) &&
    f.params.map (·.name) == [lo,hi] && lt == bytes "<" && r == bytes "result" && r == s &&
    lo == bytes "lo" && lo == lo' && hi == bytes "hi" && two == bytes "2" &&
    plus == bytes "+" && div == bytes "/" && sub == bytes "-"

private def corpus (dir : System.FilePath) (minimum : Nat) : IO (Nat × Nat) := do
  let mut files := 0
  let mut functions := 0
  for entry in ← dir.readDir do
    if entry.path.extension != some "blood" then continue
    let b := (← IO.FS.readBinFile entry.path).data.toList.map UInt8.toNat
    let some stream := lex b | throw (IO.userError s!"source lexer: {entry.path}")
    require s!"source spans: {entry.path}" (stream.source == b && stream.tokens.all fun t =>
      t.start < t.stop && t.stop ≤ b.length && (b.drop t.start).take (t.stop - t.start) == t.text)
    let some file := parse b | throw (IO.userError s!"source parser: {entry.path}")
    match file with
    | .package _ => require "descriptor in module position" (entry.fileName == "package.blood")
    | .module items =>
      require s!"expected declarations: {entry.path}" (entry.fileName != "package.blood" &&
        items.any fun i => i matches .decl _)
      if entry.fileName == "midpoint.blood" then
        require "midpoint name, clauses and body" (midpointShape items)
      for i in items do
        if let .decl ⟨_,_,_,.function _⟩ := i then functions := functions + 1
    files := files + 1
  require s!"missing source files: {dir}" (files ≥ minimum)
  return (files,functions)

private def precedence : Bool := Id.run do
  let some (.binary andOp (.test (.binary eq _ _) (.variant _ _)) (.binary lt _ _)) :=
    parseExpr (bytes "a == b is .Some(x) && x < 3") | return false
  let some (.binary orOp _ (.binary xorOp _ (.binary bitAnd _
    (.binary shift _ (.binary plus _ (.binary mul _ (.unary neg (.index _ _)))))))) :=
    parseExpr (bytes "a | b ^ c & d << e + f * ~xs[i]") | return false
  let some (.binary sub (.binary sub' _ _) _) := parseExpr (bytes "x - y - z") | return false
  let some (.binary co _ (.binary co' _ _)) := parseExpr (bytes "a ?? b ?? c") | return false
  return [andOp,eq,lt,orOp,xorOp,bitAnd,shift,plus,mul,neg,sub,sub',co,co'] ==
    ["&&","==","<","|","^","&","<<","+","*","~","-","-","??","??"].map bytes

private def declarations : Bool := Id.run do
  let input := "namespace a.b;\nconst N: u32 = 0x10u32\n\
    struct Pair<T> { pub left: T, priv right: T }\n\
    enum E<T> { A, B(T), C { value: T } }\n\
    @oath @cold @overflow(wrap) @export(\"sample\") pub fn f<T>(mut xs: Vec<Option<T>>, \
    m: simd<f32, 4>, a: [u8; 3]) -> (u8, [u32]) needs { std.Io, Clock }\n\
    requires xs.len > 0 ensures { r => r.0 == a[0] } { (a[0], [1u32; 4]) }"
  let some (.module [.scope ns, .decl ⟨_,_,_,.constant _ _⟩, .decl ⟨_,_,_,.record _ fs⟩,
      .decl ⟨_,_,_,.enumeration _ vs⟩, .decl ⟨attrs,.pub,_,.function f⟩]) := parse (bytes input)
    | return false
  let [⟨_,.mut,_,.named [v] [.named [o] [_]],_⟩, ⟨_,_,_,.simd lane 4,_⟩, ⟨_,_,_,.array _ 3,_⟩] :=
    f.params | return false
  let some (.tuple [_,.slice _]) := f.result | return false
  let .block [.tuple [.index ..,.repeat _ 4]] := f.body | return false
  return ns == [bytes "a", bytes "b"] && fs.length == 2 && vs.length == 3 &&
    attrs.map (·.path) == ["oath","cold","overflow","export"].map (fun s => [bytes s]) &&
    v == bytes "Vec" && o == bytes "Option" && lane == bytes "f32" &&
    f.needs == some [[bytes "std",bytes "Io"],[bytes "Clock"]] && f.contracts.length == 2

private def controls : Bool := Id.run do
  let some (.block [.binding (.tuple _) ..,.forLoop _ _ _ (.range _ _ true) _ _,
      .loop _ _,.cases _ [_,_]]) := parseExpr (bytes
        "{ let (x,y) = (a,b); for i in 1..=4 { if i == x { continue }; ys[i] <<= 1 }\n\
         loop (j = 0) { if j > 3 { break j }; continue(j + 1) }\n\
         match opt { .Some(v) if v > 0 => Pair { left: v, right: x }, _ => .None } }")
    | return false
  let some (.method (.slice _ none (some _) true) _ _ [(.mut,none,_),(.view,some _,_)]) :=
    parseExpr (bytes "xs[..=n].copy_to(mut ys, count: n)") | return false
  return true

private def typeHeads : Bool := Id.run do
  let some (.module [.decl ⟨_,_,_,.function f⟩]) := parse (bytes
    "fn f(g: view A -> B, h: view (A -> B), k: view (A) -> B, x: buf.Foo<u8, u16>) {}")
    | return false
  let [.arrow (.view (.named [a] [])) (.named [b] []), .view (.arrow ..), .view (.arrow ..),
      .named path [_,_]] := f.params.map Param.ty | return false
  return a == bytes "A" && b == bytes "B" && path == [bytes "buf",bytes "Foo"]

private def variantBodies : IO Unit := do
  require "empty if body and unconditional block" (parseExpr (bytes "{ if x is .A {}\n{ 1u32 } }")
    matches some (.block [.branch (.test _ (.variant _ [])) (.block []) none,.block [.literal _]]))
  require "empty while body and unconditional block" (parseExpr (bytes "{ while x is .A {}\n{ 1u32 } }")
    matches some (.block [.whileLoop (.test _ (.variant _ [])) (.block []),.block [.literal _]]))
  require "newline opens the if body" (parseExpr (bytes "{ if x is .A\n{ a }\n{ 1u32 } }")
    matches some (.block [.branch (.test _ (.variant _ [])) (.block [.name _]) none,.block [.literal _]]))
  for fields in [" { a }", "\n{ a: x }", "\n{ a, }", "\n{ .. }"] do
    let s := "if x is .A" ++ fields ++ "\n{ 1u32 }"
    require s!"variant fields before the body: {s}" (parseExpr (bytes s)
      matches some (.branch (.test _ (.record ..)) (.block [.literal _]) none))
  for body in ["{ a }", "{}"] do
    let tail := " x is .A " ++ body ++ " is _\n{ 42 } }"
    require s!"test the completed if with body {body}" (parseExpr (bytes ("{ if" ++ tail))
      matches some (.block [.test (.branch (.test _ (.variant _ [])) (.block _) none) .wild,
        .block [.literal _]]))
    require s!"test the completed while with body {body}" (parseExpr (bytes ("{ while" ++ tail))
      matches some (.block [.test (.whileLoop (.test _ (.variant _ [])) (.block _)) .wild,
        .block [.literal _]]))
  require "explicit fields before a second if test"
    (parseExpr (bytes "if x is .A { a: 1 } is true\n{ 42 }")
      matches some (.branch (.test (.test _ (.record ..)) (.literal _)) (.block [.literal _]) none))
  require "shorthand fields after a tested constructor"
    (parseExpr (bytes "if E.V { a: 1 } is E.V { a } is true { 42 }")
      matches some (.branch (.test (.test (.construct ..) (.record ..)) (.literal _)) _ none))
  require "range in the branch body after a tested constructor"
    (parseExpr (bytes "if E.V { x: 1 } is E.V { .. } && b { lo..hi; () }")
      matches some (.branch (.binary _ (.test (.construct ..) (.record ..)) (.name _))
        (.block [.range _ _ false, .tuple []]) none))
  require "an inclusive range cannot mark a record update"
    ((lex (bytes "{ ..=hi }")).any fun s => Reader.braceShape s.tokens.tail matches .other)
  require "explicit fields before pipe alternatives"
    (parseExpr (bytes "if x is .A { a, }\n|B| C { 2 }")
      matches some (.branch (.test _ (.alternatives [.record ..,_,_])) _ none))

private def contextualIs : Bool := Id.run do
  let some (.construct _ [(a,.literal one),(key,.literal two)] none) :=
    parseExpr (bytes "S {\n a: 1\n is: 2\n }") | return false
  let some (.construct _ [(_, .test ..),(other,_)] none) :=
    parseExpr (bytes "S { a: x\n is .None\n is : 2 }") | return false
  let some (.branch (.binary _ (.field _ member) (.test (.construct ..) (.record ..))) _ none) :=
    parseExpr (bytes "if a.is && Pair { x } is Pair { .. } { 1 }") | return false
  let some (.block [.branch (.field ..) (.block [.name _]) none, .call (.name call) []]) :=
    parseExpr (bytes "{ if a.is { x }\n is() }") | return false
  let some (.test _ (.tuple [_,_])) := parseExpr (bytes "x\n is (a, b)") | return false
  return [a,one,key,two] == ["a","1","is","2"].map bytes && other == key && member == key && call == key

def tests : IO Unit := do
  ResolutionTests.tests
  require "source precedence and associativity" precedence
  require "source declaration structure" declarations
  require "source control flow, patterns, calls and slices" controls
  require "view precedence and qualified buf path" typeHeads
  require "is as a field name, infix test and dotted member" contextualIs
  require "newline .Self projects a field before a leading-dot variant"
    (match parseExpr (bytes "{ x\n.Self\n.Some }") with
    | some (.block [.field (.name x) k, .variant v]) => [x,k,v] == ["x","Self","Some"].map bytes
    | _ => false)
  require "implicit .Self pattern retains its member" (Id.run do
    let some (.module [_,.decl ⟨_,_,_,.function f⟩]) := parse (bytes
      "enum E { r#Self }\nfn f(x: E) -> u64 { match x { .Self => 1u64 } }") | return false
    let .block [.cases _ [(.variant [[],name] [],none,.literal _)]] := f.body | return false
    return name == bytes "Self")
  require "refuse an extra name after .Self"
    (parse (bytes "fn f() { match x { .Self A => 1 } }")).isNone
  variantBodies
  require "move binds the comprehension source" (parseExpr (bytes "[x for x in move a.xs if x.ok]")
    matches some (.comprehension _ _ _ .move (.field ..) (some (.field ..))))
  require "parenthesized move stays in the source expression" (parseExpr (bytes "[x for x in (move xs)]")
    matches some (.comprehension _ _ _ .view (.unary ..) none))
  require "newline-separated bundle" (parse (bytes "bundle Both = {\n A.One\n B.Two\n}")
    matches some (.module [.decl ⟨_,_,_,.bundle [_,_]⟩]))
  require "bare control at EOF" ((parseExpr (bytes "return") matches some (.ret none)) &&
    (parseExpr (bytes "break") matches some (.exit none)))
  require "documented package descriptor" (parse (bytes "/// doc\nPackage { name: \"example\" }")
    matches some (.package (.construct _ [_] none)))
  for s in ["fail(MyErr { code: 7u64 })", "fail .Err", "fail .Err(1)", "fail -1", "fail[0]",
      "try(ok_fn())", "try -1", "try .Ok", "try[0]", "defer(v = 2u64)", "errdefer(out = 77u64)",
      "defer -1", "scope(max_concurrency = 4)\n{ 42 }", "with_timeout(std.time.seconds(1))\n{ 42u64 }",
      "scope(42)", "with_timeout(42)", "scope { x }", "with_timeout { x }", "let v = assert?"] do
    require s!"unsupported control head: {s}" (parse (bytes ("fn f() { " ++ s ++ " }"))).isNone
  for s in ["// π\nfn var(use: u8) { let x = use // comment\n x += 1; x }",
      "/// Example\r\n@oath\nfn f(){ r#\"the \\ is literal\"# }",
      "fn f(){ fail -= 1; try |= 1; fail.member; try?; defer = 2; errdefer.field; [fail,try] }",
      "fn f(){ r#fail(x); r#try(x); r#defer(x); r#errdefer(x); let x = defer(y) }",
      "fn f(){ r#scope(x); r#with_timeout(x); obj.scope(x); g(scope, with_timeout, assert) }",
      "fn f(){ let x = 1\n-2 }", "fn f(){ let x = 1;\n-2\nx }", "fn f(){ let x = 1\n- 2\nx }",
      "fn f(@unused a: u8, b: u8 = 1u8) {}",
      "fn f(a: u64 = 1\n is: u64 = 2) { g(a: 1\n is: 2) }", "fn f(){ [return]; loop { [break] } }",
      "fn f() { (0b11u8, 0xFF, 1_000u64, -128i8, 3.14e-2f32, 1f64) }",
      "fn f() { ('λ', '\\n', '\\x41', '\\u{1f600}', \"\\\"\\\\\\t\", b\"\\xFF\") }",
      "fn f() { let .Some(x) = opt else { return }; assert x != 0; a[..] }"] do
    require s!"source syntax: {s}" (parse (bytes s)).isSome
  for s in ["import std.io", "use std.io", "fn f(){var x = 1}", "fn f(){let mut x = 1}",
      "/// no target", "fn f(){\n/// misplaced\nx }", "fn f(x: simd<f32,0>){}",
      "fn r#fail() {}\nfn f(){fail()}", "fn f() -> i64 { let x = 1i64\n -2i64\n x }",
      "fn f(){ x\n-y; z }", "fn f(){ _ = x }", "bundle Empty = {}",
      "fn f(){ while x is .A { a: 1 } is true\n{ 42 } }", "fn f(){ if x is .A { a\n a }\n{ 42 } }",
      "fn f(){ if { x } is 1 && Pair { a: 1 } == p { true } else { false } }",
      "fn f(){ if x is .A { a }\n|y| y }",
      "fn f(@unused x: u8 = 1u8) {}", "fn f(x: buf<u8, u16>) {}",
      "fn f(){ /* block */ }", "fn f(){x as u64}", "fn f(){x = 0 x}", "fn f(x: u8, x: u8){}",
      "fn f() requires { x }", "fn f() ensures { r => r }", "fn f(){x} junk", "fn f(){x]"] do
    require s!"source refusal: {s}" (parse (bytes s)).isNone
  for s in ["0x", "0b102", "1e+", "1e_2", "1.2i8", "1z", "256u8", "128i8", "1 - 128i8",
      "'ab'", "''", "\"\\q\"", "'\\u{}'", "'\\u{D800}'", "'\\x80'", "\"open", "[a; 0]",
      "xs[..=]", "a..b..c", "a +", "x y", "f(x: 1, 2)", "P { x, x }", "f() += 1",
      "S { a: 1 is: 2 }", "[x for x in mut xs]"] do
    require s!"source expression refusal: {s}" (parseExpr (bytes s)).isNone
  for b in [[0x80],[0xc0,0x80],[0xe2,0x82],[0xed,0xa0,0x80],[0xf4,0x90,0x80,0x80],[256]] do
    require "ill-formed bytes even in comments" (lex ([47,47] ++ b)).isNone
  let mut files := 0
  let mut functions := 0
  for (dir,minCount) in [("../examples",12),("../release-examples/prime",2),
      ("../release-examples/search",2),("../examples/oaths",4),("../examples/primes",7),
      ("../examples/slices",1),("../release-examples/border",2),("../release-examples/guarded",2)] do
    let (n,f) ← corpus dir minCount
    files := files + n
    functions := functions + f
  IO.println s!"Checked Blood source: {files} complete files, {functions} functions, spans and refusal controls"

end Checks.Source
