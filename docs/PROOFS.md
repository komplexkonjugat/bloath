# Writing native proofs in Bloath 2027.1.0

A `.proof` file either proves reusable lemmas or supplies an argument for
roles chosen by the consumer. Start directly with declarations or an
attachment. There is no version header. For an older file, see
[Migrating from 0.9.x to 2027.1.0](#migrating-from-09x-to-202710).

## Short attachments

How many samples does an Opus frame contain? The
[reference decoder](../release-examples/ecosystem/frame_samples/reference.blood)
from `libopus-blood` branches on a header byte. The
[rewrite](../release-examples/ecosystem/frame_samples/frame_samples.blood)
looks up the answer in two packed integers. The
[pinned oath](../release-examples/ecosystem/frame_samples/oath.lock)
requires both versions to return normally and agree for all 256 header values.
The [attachment](../release-examples/ecosystem/frame_samples/frame_samples.proof)
needs just one step:

```text
attach entry { finish by exits; }
```

With [Bloath installed](OFFLINE.md#prepare-the-tools), run from the
repository root:

```sh
d=release-examples/ecosystem/frame_samples
bloath check "$d/frame_samples.blood" example.frame_samples \
  --mode typed --proof "$d/frame_samples.proof" --json
```

Read `targets[0].goals[0].need` to see the obligation Bloath built for
`entry`. The `exits` method checks the return values and the safety of
operations such as the shifts in the lookup. The goal's `result.status`
is `proved`. Check the whole target too: `pinned` is `true`, `residual`
is empty and `verdict` is `PROVED`.

Two other [ecosystem rewrites](../release-examples/ecosystem/) use the
same attachment shape. [slots_of](../release-examples/ecosystem/slots_of/slots_of.proof)
uses `thresholds` to compare a doubling loop with a sequence of shifts.
[value_size](../release-examples/ecosystem/value_size/value_size.proof)
uses `columns` to compare an eight-bit scan with a masked multiplication
and remainder.

## Files and names

The [scanner](../declarative/syntax.blood) accepts ASCII identifiers
beginning with a letter or underscore, followed by letters, digits or
underscores. A lone underscore cannot name a declaration. Use `//` for a
line comment. Names and literals have a 64-byte limit. A source may have
up to 262,144 bytes and 32,768 tokens; the parser caps nesting at 48.

The [parser](../declarative/parser.blood) reads the following parts in order.
See the [formal grammar](#formal-grammar-ebnf) for the exact syntax.

1. An optional `prelude words_v1` for an attachment.
2. Zero or more `import` lines. Each takes one module name, followed by a
   line break or semicolon.
3. One or more library declarations **or** one or more `attach` blocks.
   The file cannot mix these forms. An imported file must be a library.

Within a library:

| Declaration | Meaning |
|---|---|
| `let Unit = true;` | A transparent name with no parameters |
| `fn Choose(b, yes, no) = select(b,no,yes);` | A transparent function with tree parameters by default |
| `pred Holds(b) = b == fork(nil,nil);` | A definition returning `bool` |
| `lemma zero_add(slot,n) ensures add(nil,n) == n; { finish by compute; }` | A checked law, using `add` defined below |

Functions and lemmas take a parenthesized parameter list, even when empty.
Write `name: sort` for a typed parameter. A lemma has zero or more named
`requires` clauses, each ending in `;`, then `ensures`, its goal, `;` and a
proof block. The checker validates unused definitions and lemmas too.

## Prove an equation

This example comes from [the logic library](../math/logic.proof).
Here a decision is stored as a tree. The first arm of `select` is taken
on `nil`; the second is taken on a fork.

```text
pred Holds(b) = b == fork(nil,nil);
fn Choose(b, yes, no) = select(b,no,yes);

lemma choose_yes(b,x,y) requires h: Holds(b);
ensures Choose(b,x,y) == x; {
    rewrite h forward at lhs;
    finish by compute;
}
```

`h` gives an equation. Rewriting the left side in the forward direction
replaces `b` by `fork(nil,nil)`. Computing now selects `x`. Reversing the
direction would instead look for the fork on the left side of the goal.
If several occurrences match, use a consumer-selected occurrence or break
the calculation into unambiguous intermediate equations.

## Expressions and safety

The [sorts](../declarative/expr.blood) are `Tree`, `bool`, `Nat`, `Int`,
`u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32` and `i64`. The spellings
`tree`, `nat` and `int` are also accepted for the corresponding sorts.

* Tree expressions include `nil`, `fork(l,r)`, `left(t)`, `right(t)`,
  `select(test,on_nil,on_fork)` and `fold(input,base,binder,step)`.
  `fst` and `snd` are projection aliases.
* Use `true`, `false`, `!`, `&&` and `||` for Boolean reasoning. Equality
  uses `==`. `exists(x,left(p) == x)` binds a tree variable. A closing
  `witness` step supplies an expression and proves the resulting goal.
* Unsuffixed numeric expressions can take their sort from the other
  operand. `2u8` fixes its width. `nat(x)` lifts an unsigned word and
  `int(x)` lifts a signed word. Neither operation erases the checks needed
  to evaluate `x`.
* `Def(e)` asks whether `e` is defined. A checked sum such as `x + 1`
  requires a range proof. `x +% 1` expresses wrapping arithmetic.
  Corresponding wrapping operators include `-%` and `*%`. Short-circuiting
  determines which guard must hold on each branch.

In increasing order of precedence: `||`, `&&`, comparisons, `|`, `^`,
`&`, shifts, additive operators, multiplicative operators. Parenthesize
mixed expressions to make the intended grouping visible. The
[elaborator](../declarative/elaborate.blood) tracks definedness separately
from the value, including inside a negation.

## Calculate and use induction

In [addition](../math/addition.proof) a number counts right edges
until `nil`. `add(n,m)` prepends that many unary cells to `m`. The leading
`slot` parameter keeps the fold binder in the same slot when a law is
specialized in another proof.

```text
fn add(n,m) = fold(n,m,t,fork(nil,right(right(t))));

lemma add_zero(slot,n,b) ensures add(add(n,nil),b) == add(n,b); {
    induction n {
        nil => { finish by compute; }
        fork(head,tail) => {
            calc step {
                from add(add(n,nil),b);
                == fork(nil,add(add(tail,nil),b)) by compute;
                == fork(nil,add(tail,b)) by congr using [tail_ih];
                == add(n,b) by compute;
            }
            finish by step;
        }
    }
}
```

The fold step receives the original fork on the left and the two recursive
answers on the right. Thus `right(right(t))` is the answer for the tail.
The branch has induction hypotheses `head_ih` and `tail_ih`. Only the latter
is used here. Each `calc` link has its own check; the name `step` denotes
the equality between the first and last expressions.

## Modular imports

`import addition` makes `addition.add` and `addition.add_assoc` available.
Use a qualified name for a direct dependency. Unqualified names refer to
the current file. The [loader](../declarative/sources.blood) checks the
whole dependency closure, including duplicate names, cycles and depth.
Project sources and installed sources have separate lookup tables. A
project file cannot shadow an installed dependency of the
[versioned prelude](../declarative/prelude.blood).

Here are two complete sources from the [import tests](../declarative/branch_tests.blood).
The consumer supplies the first with module name `fields`:

```text
lemma busy(p: Tree) requires zero: left(p) == nil;
ensures left(p) == nil; { finish by zero; }
```

The second source imports it:

```text
import fields
lemma zero_busy(pair: Tree) requires idle: left(pair) == nil;
ensures left(pair) == nil; {
    have checked: left(pair) == nil
        by fields.busy { p: pair } using [idle] where { zero by idle; };
    finish by checked;
}
```

`{ p: pair }` instantiates a named parameter. `using [idle]` selects facts.
`where` supplies a proof for the named premise `zero`. The premise is a
new obligation. It cannot be supplied by a text substitution alone.
`have` names the resulting fact within the block.

## Choose a step

| Form | Use |
|---|---|
| `finish by h;` | Close the current goal with an in-scope fact `h` of the same conclusion |
| `finish by compute;` | Ask for a derivation by computation |
| `finish by logic;` or `finish by word;` | Try the bounded solver on a logical or word expression |
| `finish by congr using [tail_ih];` | Lift a selected equality through the surrounding expression |
| `finish by trans using [a,b];` | Compose two equalities with the same middle expression |
| `split active { true => { finish by logic; } false => { finish by logic; } }` | Split on a Boolean expression, with coverage checked separately. `cases` is an alias. |
| `induction n` | Close with `nil` and `fork` branches as above |
| `enumerate` | Prove all cases in an inclusive `lo..=hi` range and establish coverage of the original domain |
| `witness` | Introduce an existential by proving the body for the chosen value |

A closing split or induction ends its enclosing block. A calculation and an
`at` block can be followed by more steps. Use `by ?` or `by ?name` while
editing to request an open goal. A hole always prevents a complete proof,
even in an unused `have`. See [method selection](../declarative/methods.blood)
and [branch checking](../declarative/branches.blood).

## Attaching a proof to a Blood function

An attachment must cover exactly the consumer's roles in order. Bloath
supplies `entry`. A site selector identifies a pre-existing obligation
by side (`ref` or `impl`), kind (`loop`, `bounds`, `read`, `expr` or `call`)
and source text between backticks. A doubled backtick escapes a backtick.
An optional `within` selector narrows the source context. Each mode supplies
its own sites; parsing a selector does not create one.

### Migrating from 0.9.x to 2027.1.0

Bloath 2027.1.0 accepts only the native proof language.
Replace each old `.proof` file in full with headerless 2027.1.0 syntax.
Run `bloath scaffold PATH FUNCTION` to see the roles and sites for the
current code. Keep the same reviewed inputs and prove each goal again.

| 0.9.x | 2027.1.0 |
|---|---|
| `proof 1;` | Remove the header. Start with an import, declaration or attachment. |
| `attach entry := fn(...) =>` | `attach entry { ... }` uses the parameters of the selected function. |
| `by_bv`, `by_word`, `by_finite`, `by_lanes`, `derive` | Use `summarize` for a loop, `have` for facts, `calc` for equations, `split` for cases, `rewrite` for substitutions and `finish` to close the goal. |
| Positional `refl` tails | Give the method named fields such as `{ stride: 7, steps: 6, samples: 9 }`. |

**Before (0.9.x):** `varint_len` combined a loop proof and a bitwise
calculation in one expression.

```text
import loops
import normalize
import invariants
import mersenne

attach entry := fn(v,h) =>
    let fit = in_domain64(v,h);
    let p: pow2(7) == 128 = by_word;
    rw(fit,symm(p),by_bv(stride_loop(64,v,6,7,9,1,fit,refl,refl,refl,refl)))
```

**After (2027.1.0):** name the loop in the
[reference](../release-examples/ecosystem/varint_len/reference.blood) and
use its summary to check the [replacement](../release-examples/ecosystem/varint_len/varint_len.blood).
Here is the complete [attachment](../release-examples/ecosystem/varint_len/varint_len.proof):

```text
attach entry {
    summarize ref.loop `while x >= 128u64` as length
        by shift_count { stride: 7, steps: 6, samples: 9 };
    finish by lanes using [length];
}
```

```sh
d=release-examples/ecosystem/varint_len
bloath check "$d/varint_len.blood" example.pb_varint_len \
  --mode u64 --proof "$d/varint_len.proof" --json
```

The example's `oath.lock` selects the reference loop, which removes seven
bits per iteration. Inspect the `covered`, `shift`, `end` and `safe`
obligations before the `length` summary and
`finish` goal. In particular `64 <= (9 + 1) * 7` justifies coverage of the
input width. `samples` does not restrict verification to nine inputs.
Compare [ilog](../release-examples/ecosystem/ilog/ilog.proof): its
[reference](../release-examples/ecosystem/ilog/reference.blood) shifts by
one bit per iteration, so its summary uses `stride: 1` and `samples: 64`.

## Inspect proof costs

The [report](../declarative/json_v2.blood) from `--json` includes `rev`,
`scope`, `targets` and `exit`. For each target:

1. Follow `roots` into `goals`. Read `vars`, `given` and `need`.
   `deps` lists dependencies and `blocked` identifies open prerequisites.
2. Check `result.status`. `proved` includes a local certificate and bill.
   `hole` and `unproved` remain open. `falsified` can describe a **local**
   closed expression; it gives no assurance that a program reaches it.
   The diagnostic `witness` field may be null.
3. Inspect the job with `role: "target"`. Its `total.ticks` is the graph
   work bill. `rows` counts expanded rows, `fixed` the expanded bytes,
   `pin_d` and `proof_d` the two compact lengths. `oks`, `okp` and `okc`
   report transport sizes. Search ticks are accounted for separately.
4. Require the complete target verdict. A focused snapshot describes a
   dependency slice and has no target verdict, plan or target job.

To see an open goal, save `attach entry { finish by ?entry; }` as
`open.proof` and rerun the [frame_samples command](#short-attachments)
with `--proof open.proof`. The goal's `result.status` is `hole` and
`result.hints` suggests `exits`. There is no target job or counterexample.
The verdict is `UNKNOWN` and the command exits with status 2.

## Find a library

The native standard library lives in [`math/`](../math/).
Use [order](../math/order.proof) and [halves](../math/halves.proof)
for arithmetic, [iteration](../math/iteration.proof) and
[recursion](../math/recursion.proof) for progress, and
[sorting](../math/sorting.proof), [search](../math/search.proof)
and [views](../math/views.proof) for sequences. The
[library tests](../math/batch_a_tests.blood) show how the
consumer supplies named sources and requests closed certificates. The
[offline guide](OFFLINE.md) explains how to retain and check the exports.

## Formal grammar (EBNF)

Start at `file`. Quoted strings are literal spellings. Juxtaposition means
sequence, `|` means choice, and parentheses group alternatives. The suffixes
`?`, `*` and `+` mean optional, zero or more, and one or more. `-` excludes
whole spellings. In lexical rules, `[...]` matches one character, `[^...]`
excludes characters and `#x` introduces a hexadecimal character code.

### Tokens and names

The [scanner](../declarative/syntax.blood) skips `space` and `comment`
between tokens. It takes the longest name or digit-led token, recognizes
`//` before `/`, and takes a two-character symbol before a single one.
Only LF advances the line number. Non-ASCII text is allowed only inside
comments and selectors.

```ebnf
space       ::= #x20 | #x09 | #x0A | #x0C | #x0D
comment     ::= "//" [^#x0A]*
token       ::= name | numberToken | quoted | symbol
name        ::= [A-Za-z_] [A-Za-z_0-9]*
numberToken ::= [0-9] [A-Za-z_0-9]*
quoted      ::= "`" ([^`] | "``")* "`"
symbol      ::= "==" | "!=" | "<=" | ">=" | "=>" | "->" | "&&" | "||"
              | "<<" | ">>" | ".." | "+%" | "-%" | "*%"
              | "(" | ")" | "{" | "}" | "[" | "]" | "<" | ">" | "="
              | "!" | ":" | "," | ";" | "?" | "+" | "-" | "*" | "/"
              | "%" | "&" | "|" | "^" | "~" | "."

id          ::= name - ("_" | reserved)
reserved    ::= "prelude" | "import" | "attach" | "summarize" | "have"
              | "calc" | "from" | "split" | "at" | "within" | "rewrite"
              | "forward" | "backward" | "finish" | "by" | "using" | "where"
              | "enumerate" | "in" | "lemma" | "requires" | "ensures" | "pred"
              | "fn" | "let" | "witness" | "fold" | "induction" | "cases"
              | "as" | "true" | "false" | "nil" | "fork" | "exists" | "Type"
              | "Sigma" | "qed" | "sorry" | "admit" | "axiom" | "assume"
              | "trust" | "unsafe"
reference   ::= id ("." member)*
member      ::= id - (negMethod | binaryMethod)
selector    ::= quoted - "``"
```

Names are case-sensitive. Each `name` or `numberToken` has at most 64
bytes. Inside backticks, `//` and line breaks are text. The scanner
consumes doubled backticks as a pair; the parser decodes each pair to
one backtick and rejects an empty selector. The file limits are 262,144
bytes and 32,768 tokens, excluding the end marker. The parser allows 48
simultaneously active calls to its block, reason and expression parsers
combined, including recursive calls for operands.

### Files and declarations

In the [parser](../declarative/parser.blood), `EOF` tests for end of input.
`LINE` tests whether the next token starts on a later line than the header
name. Both tests consume nothing. A header consumes a following semicolon
even across a line break. The only [prelude](../declarative/prelude.blood)
is `words_v1`; it selects the attachment form.

```ebnf
file        ::= (prelude? import* attachment+ | import* declaration+) EOF
prelude     ::= "prelude" "words_v1" headerEnd
import      ::= "import" id headerEnd
headerEnd   ::= ";" | LINE | EOF
attachment  ::= "attach" id block
declaration ::= definition | lemma
definition  ::= (("let" id | "fn" id params) result? | "pred" id params) body
result      ::= (":" | "->") id
body        ::= "=" expr ";" | "{" expr "}"
params      ::= "(" (param ("," param)*)? ")"
param       ::= id (":" id)?
lemma       ::= "lemma" id params requires* "ensures" expr ";" block
requires    ::= "requires" field ";"
field       ::= id ":" expr
```

Import names, declaration names and attachment roles must be distinct
within a file. Parameters and `requires` labels must be distinct within
a declaration.
Parameters default to `Tree`. A `pred` always returns `bool`; `let` and
`fn` infer the result sort when `result` is absent.

### Blocks, steps and sites

```ebnf
block       ::= "{" step* closing "}"
step        ::= have | summarize | calc | at | rewrite
have        ::= "have" field reason ";"
summarize   ::= "summarize" site "as" id reason ";"
calc        ::= "calc" id "{" "from" expr ";" link+ "}"
link        ::= "==" expr reason ";"
at          ::= "at" site block
rewrite     ::= "rewrite" method ("forward" | "backward") "at" endpoint tail ";"
endpoint    ::= "lhs" | "rhs" | "goal" | site
site        ::= ("ref" | "impl") "." kind selector ("within" selector)?
kind        ::= "loop" | "bounds" | "read" | "expr" | "call"

closing     ::= split | induction | finish
split       ::= ("split" | "cases") expr "{"
                "true" "=>" block "false" "=>" block "}"
induction   ::= "induction" id "{" "nil" "=>" block
                "fork" "(" id "," id ")" "=>" block "}"
finish      ::= ("finish" reason | enumerate | witness) ";"
```

Each block has exactly one closing step. Its `have`, `summarize` and `calc`
names must be distinct. The [checker](../declarative/block.blood) also
rejects a local name that hides a binding or fact in scope. Only `rewrite`
accepts `lhs`, `rhs` and `goal` as alternatives to a source site.

### Reasons and methods

```ebnf
reason        ::= "by" justification
justification ::= hole | enumerate | witness | block | method tail
hole          ::= "?" (ADJACENT id)?
enumerate     ::= "enumerate" id "in" expr ".." "=" expr reason
witness       ::= "witness" expr reason
method        ::= reference fields?
fields        ::= "{" field ("," field)* ","? "}"
tail          ::= using? where?
using         ::= "using" "[" (reference ("," reference)*)? "]"
where         ::= "where" "{" override+ "}"
override      ::= id reason ";"
```

`ADJACENT` tests for no intervening bytes and consumes nothing: write
`?name` or a bare `?`. Field names must be distinct within `fields`,
and override labels within `where`.
Only `fields` allows a trailing comma. A `rewrite` puts the method before
the direction and its `using` and `where` clauses after the endpoint.

`enumerate` and `witness` can close a block directly or follow `by`.
Both still require a reason for the inner goal. The range delimiter `..=`
is two tokens. The [branch checker](../declarative/branches.blood) requires
unsuffixed natural literals as bounds, in ascending order or equal, and
an integer index. It checks every case and coverage. Induction requires
a tree variable and two distinct fresh child names.

A method can name an in-scope fact or a lemma. The following lists give
the [built-in methods](../declarative/methods.blood), [linked methods](../declarative/linked.blood)
and prelude aliases. These names are contextual: the parser accepts a
`reference` and the checker resolves it for the current goal.

```ebnf
builtinMethod ::= "refl" | "trans" | "congr" | "auto" | "exact" | "assumption"
                | "compute" | "reduce" | "word" | "bv" | "decide" | "logic"
                | "simp" | "normalize" | "obvious" | "symm"
linkedMethod  ::= "recurrence" | "scan" | "shift_count" | "lanes" | "midpoint"
                | "exits" | "columns" | "thresholds"
preludeAlias  ::= "shift_count" | "halve_count"
```

For a lemma, fields name parameters and overrides name `requires` clauses.
The [linked `shift_count` rule](../declarative/shift.blood) takes optional
`stride`, `steps` and `samples` fields and accepts overrides for `covered`,
`shift`, `end` and `safe`. The `words_v1` prelude maps `halve_count` to
`invariants.halving_count` and `shift_count` to `invariants.stride_loop`.
On a linked shift summary, `shift_count` uses the linked rule.

### Expressions and precedence

Each row from `expr` through `product` adds one left-associative tier,
from weakest to strongest. Prefix operators nest to the right. Postfix
word calls bind most tightly and can be chained.

```ebnf
expr         ::= conjunction ("||" conjunction)*
conjunction  ::= comparison ("&&" comparison)*
comparison   ::= bitOr (("==" | "!=" | "<" | "<=" | ">" | ">=") bitOr)*
bitOr        ::= bitXor ("|" bitXor)*
bitXor       ::= bitAnd ("^" bitAnd)*
bitAnd       ::= shift ("&" shift)*
shift        ::= sum (("<<" | ">>") sum)*
sum          ::= product (("+" | "-" | "+%" | "-%") product)*
product      ::= unary (("*" | "/" | "%" | "*%") unary)*
unary        ::= ("!" | "-" | "~") unary | postfix
postfix      ::= primary ("." (negMethod "(" ")" | binaryMethod "(" expr ")"))*
negMethod    ::= "wrapping_neg" | "checked_neg"
binaryMethod ::= "wrapping_add" | "wrapping_sub" | "wrapping_mul"
               | "checked_add" | "checked_sub" | "checked_mul"
               | "checked_div" | "checked_rem"
primary      ::= numberToken | "true" | "false" | "nil" | "(" expr ")"
               | (reference | "fork" | "fold" | "exists") arguments?
arguments    ::= "(" (expr ("," expr)*)? ")"
```

A `reference` stops before a dot followed by a word method. The method
can also be called as a function with the receiver as its first argument.
`checked_add`, `checked_sub`, `checked_mul`, `checked_div` and `checked_rem`
use `+`, `-`, `*`, `/` and `%`, respectively. The wrapping forms use
`+%`, `-%` and `*%`. Both `checked_neg` and `wrapping_neg` subtract the
receiver from zero, using `-` and `-%`, respectively.

The [expression checker](../declarative/elaborate.blood) checks names,
arity and sorts after parsing. In particular:

| Form | Arguments |
|---|---|
| `left`, `right`, `fst`, `snd` | One tree |
| `fork`, `select` | Two trees for `fork`; test, nil arm and fork arm for `select` |
| `fold` | Input tree, base tree, binder name, tree step |
| `exists` | Binder name, Boolean body |
| `nat`, `int` | One unsigned or signed word, respectively |
| `Def`, `Holds` | One expression for `Def`; one Boolean for `Holds` |
| `math.pow2`, `math.capacity`, `math.narrow` | A natural width, plus a natural value for `math.narrow` |

### Sorts and integer literals

The parser reads a sort as an `id` and a numeric atom as a `numberToken`.
The [sort and literal checks](../declarative/expr.blood) accept the
following spellings, each within a single token:

```ebnf
sort        ::= "Tree" | "tree" | "bool" | "Nat" | "nat" | "Int" | "int" | wordSort
wordSort    ::= [ui] ("8" | "16" | "32" | "64")
integer     ::= (decimal | hex | binary) wordSort?
decimal     ::= [0-9] ("_"? [0-9])*
hex         ::= ("0x" | "0X") hexDigit ("_"? hexDigit)*
hexDigit    ::= [0-9A-Fa-f]
binary      ::= "0b" [01] ("_"? [01])*
```

The magnitude must fit `u64` before conversion and the value must fit
its sort. A leading `-` is a prefix operator. Without a suffix or an
inferred sort, a numeral defaults to `Nat` and a negated numeral to `Int`.
