# Writing and checking mathematical proofs

Build [Bloath](../README.md#get-started) and put `build/bin` on `PATH`.
From the repository root, try:

```sh
bloath proof check math/foundations.proof
bloath proof check math/paths.proof
bloath proof check math/sorting.proof --json
```

Each command checks a complete ordered collection of definitions and theorems.
Proofs concern the pure functions defined in these files. To connect a
proof to a Blood function, use the [linked verifier](BRIDGE.md). It uses
the same calculus. You can [attach derivations](#attaching-a-proof-to-a-blood-function)
for an inline contract or supply an [oath](OATHS.md), a specification
pinned outside the function, and a proof graph.
For an example shared by two algorithms, see the [prime library](../math/primes.proof)
and its use in [trial division and a sieve](PRIMES.md).

## Offline guide

`bloath guide` works with the executable alone, even outside a checkout.
Use `bloath guide grammar` for the `.proof` grammar, `bloath guide tactics`
for worked examples, and `bloath guide workflow` for the commands from
pinning through Replay and build. To find a theorem by name:

```sh
bloath guide math | grep 'theorem zero_add('
bloath guide math --json
```

Add `--json` to any topic for `version: 1`, `topic`, `text` and `modules`.
The default topic is `overview`. Only `math` populates `modules`, in file
name order. Each element gives the module `name` and its `theorems` in
declaration order, including parameter and result types. A file with
only definitions has an empty list. Unknown topics exit 2.

## Proof graph kernel (`--proof-graph`)

Alongside `oath.core` (`kernel/core/`), Bloath 0.9.0 includes the 620-line
pure-Blood `OathKernel` (`oath_kernel/kernel/`), supporting `OKC1`/`OKP1`
certificates, Compact Codecs C and D, cross-goal DAG sharing, and seven
structured zero-`.proof` cuts. Pass `--proof-graph` to `bloath proof`:

```sh
bloath proof check --proof-graph FILE.proof [--json]
bloath proof export --proof-graph FILE.proof --out FILE.pin [--json]
bloath proof certify --proof-graph FILE.proof --out FILE.okp [--json]
bloath proof replay --proof-graph FILE.proof|FILE.pin FILE.okp [--json]
```

## Proof grammar

For optional `.proof` syntax highlighting, see [editors/vscode/](../editors/vscode/README.md)
for VS Code and [editors/vim/](../editors/vim/README.md) for Vim and Neovim.

Start with [a first theorem](#a-first-theorem) or look up a form here.
In this EBNF, quotes mark literals, `?` means optional, `*` means zero or
more, `+` means one or more, and `-` excludes exact spellings. Brackets
denote character classes. `LF` is a line feed (`\n`), `EOF` the end of the file.

```ebnf
file      ::= ("import " id (LF | EOF))* derive? item*
derive    ::= "derive " ("double" | "scale" | "finite" (" " "+"? decimal)?) LF
item      ::= ("def" | "theorem") signature "{" expr "}" ";"? | "theorem" signature ";"
            | "infix" ("+" | "-" | "*") "=" (name | qualified) ";"?
            | "attach" ("entry" | "live" | "domain" | "expected") ":=" expr ";"?
signature ::= name ("(" params? ")")? "->" expr
params    ::= binder ":" expr ("," binder ":" expr)* ","?
fnParam   ::= binder (":" expr)?
binder    ::= name | "_"
expr      ::= equality ("->" expr)?
equality  ::= sum ("==" sum)?
sum       ::= product (("+" | "-") product)*
product   ::= call ("*" call)*
call      ::= atom ("(" args ")" | "<" args ">")*
args      ::= expr ("," expr)* ","?
atom      ::= qualified | bare | natural | "_" | "?" | "(" expr ")" | "Type" ("(" decimal ")")?
            | "fn" "(" fnParam ("," fnParam)* ","? ")" "=>" expr | "forall" "(" params ")" "->" expr
            | "let" name (":" expr)? "=" expr ";" expr
            | "cases" expr "{" "True" arm "False" arm "}"
            | "induction" name "{" (nat | vector | list) ","? "}"
arm       ::= "(" binder ")" "=>" expr ","?
nat       ::= "Zero" base "Succ" "(" binder "," binder ")" "=>" expr
vector    ::= "Nil" base "Cons" "(" binder "," binder "," binder "," binder ")" "=>" expr
list      ::= "Empty" base "Link" "(" binder "," binder "," binder ")" "=>" expr
base      ::= "=>" expr ","?
qualified ::= id "." name
bare      ::= id - ("_" | "Type" | "fn" | "forall" | "let" | "cases" | "induction")
name      ::= bare - ("def" | "theorem" | "infix" | "import" | "rw" | "refl" | "cong" | "symm"
            | "trans" | "rewrite" | "pair" | "fst" | "snd" | "Nat" | "Zero" | "Succ" | "NatElim"
            | "Vector" | "Nil" | "Cons" | "VecElim" | "Id" | "Refl" | "IdElim" | "Sigma" | "Pair"
            | "First" | "Second" | "Bool" | "True" | "False" | "BoolElim" | "BoolElim1"
            | "List" | "Empty" | "Link" | "ListElim" | "ListElim1")
id        ::= [A-Za-z_] [A-Za-z_0-9]*
natural   ::= decimal | ("0x" | "0X") [0-9a-fA-F]+
decimal   ::= [0-9]+
comment   ::= "//" [^\n]*
```

The [loader](../proofcli/source.blood) reads the [import header](#files-and-names)
first. Only a linked graph attachment can follow it with a
[`derive` directive](#linked-proofs-with-derive). The [lexer](../proof/syntax.blood)
skips spaces, tabs, line feeds, form feeds, carriage returns and comments
between tokens. Comments can contain UTF-8. Each token is at most 64 bytes.

- Only modular files allow `qualified`, which the [parser](../proof/parser.blood)
  tries first. A `(` after `Type` opens a decimal level from 0 to 31.
  Bare `Type` means `Type(0)`. Both `?` and `_` are holes in expressions.
- Application binds tightest. Arithmetic groups left, `==` cannot chain,
  and `->` groups right. The bodies of `fn`, `forall` and `let` extend
  as far right as possible. Use `cases` for Booleans and `induction` for
  recursion. `if`, `match` and `alias` are ordinary identifiers.
- [Tactics](#checked-tactics) parse as names or applications. `f<a,b>` and
  `f(a,b)` parse alike. Only a declaration can have an empty parameter list.
- A `;` in place of a theorem body leaves a hole. When reconstructing
  statements for `proof replay`, the parser skips balanced theorem bodies. Only
  [attachments](#short-attachments) accept `attach`, in the requested order.

## A first theorem

Save this as `math/successor.proof`:

```text
import foundations

theorem next_right(n: Nat) -> n + 1 == Succ(n) {
    induction n {
        Zero => refl
        Succ(k, ih) => ?
    }
}
```

Run `bloath proof goals math/successor.proof --json`. A hole stops the
check. Look at `diagnostic.expected`, `diagnostic.assumptions` and
`diagnostic.at`. The induction hypothesis `ih` says `k + 1 == Succ(k)`.
The successor branch must establish `Succ(k) + 1 == Succ(Succ(k))`. Since
addition recurses on its first argument, the left side computes to
`Succ(k + 1)`. Apply `Succ` to both ends of `ih`:

```text
        Succ(k, ih) => cong(Succ, ih)
```

Run `bloath proof check math/successor.proof` after replacing the hole.
Alternatively the existing `add_succ` and `add_zero` give the whole proof
as `trans(add_succ(n,0), cong(Succ, add_zero(n)))`.

Theorems may refer to earlier checked theorems. Definitions are transparent:
their values participate in conversion. Theorem bodies stay opaque. There is
no axiom or unchecked recursive declaration.

### Read a failed conversion

Run `bloath proof check math/rejected/append_length.proof --json`.
This [deliberately incorrect append](../math/rejected/append_length.proof)
promises one extra element. It exits 1. In `diagnostic`:

- `file`, `at.line`, `at.column` and `declaration` point to `append`, line
  10, column 16. `conversion_site` is `induction base`.
- `assumptions` includes `ys : Vector<T, m>`. The goal requires
  `Vector<T, ((0 + m) + Succ(0))>` (`expected`); returning `ys` gives
  `Vector<T, m>` (`inferred`). Correct the length in the statement.
- `code` is `E_GOAL_MISMATCH`. `budget.cause` is `none`, with 1,999,332
  fuel and 65,169 arena nodes left. Increasing proof search cannot make
  the two lengths equal.

An exhausted elaboration budget reports `limit` instead. Check `budget.cause`
and the remaining fuel, arena space and, when exporting tables, node allowance.
For long terms the printer uses `…`. Source failures in linked attachments
also include `diagnostic` in JSON; the linked verdict is `UNKNOWN` (exit 2).
If a specification fails to elaborate, `oath --json` returns `reason`
and `diagnostic` without a candidate digest (exit 2).

## Reading the language

| Source | Meaning |
|---|---|
| `Type`, `Type(1)`, … | Predicative universes starting at level zero. `Type : Type(1)`. |
| `forall(x: A) -> B(x)` | Dependent function type. `A -> C` ignores the argument. |
| `fn(x) => body` | Lambda checked against a function type. Supply `fn(x: A)` to synthesize its type. |
| `f(a,b)` | Curried application, equivalent to `f(a)(b)`. Partial applications are useful with `cong`. |
| `Sigma(A, fn(x) => B(x))` | Dependent pair type. Write `pair(a,b)` in checking position and project with `fst` and `snd`. |
| `x == y` | Identity type for values of a common small type. `refl` checks by conversion; `refl(x)` synthesizes a path. |
| `symm(p)`, `trans(p,q,...)`, `cong(f,p)` | Reverse, compose, or apply a function with constant result type to a path. |
| `rewrite(p,B,d)` | Transport `d : B(x)` along `p : x == y` to `B(y)`. |
| `rw(p,q,...,d)` | Rewrite the goal left to right, then check `d`. Matches all syntactic occurrences under binders; use explicit transport for a different motive. |
| `let u = value; body` | Local abbreviation. An optional `: A` specifies a type. The value is checked even if unused. |
| `cases b { True(t) => ... False(f) => ... }` | Split on a Boolean expression. Each branch has an equation, `b == True` or `b == False`. |

`induction` expects a local variable and a goal. Its branches provide both
structural recursion and induction:

| Type | Base | Step and available data |
|---|---|---|
| `Nat` | `Zero` | `Succ(k, ih)` |
| `Vector<T,n>` | `Nil` | `Cons(k, x, tail, ih)` where `tail : Vector<T,k>` |
| `List<T>` | `Empty` | `Link(x, tail, ih)` |

`ih` is the recursive result for the predecessor or tail. To use it at
different values of another argument, put that argument in the result type:
`def le(a: Nat) -> Nat -> Bool` in [order.proof](../math/order.proof)
returns a function, so `ih` accepts any right operand. Vector induction
abstracts the length and vector together. Move assumptions depending on
them into the result with `forall` when the motive requires it.

`Nat` and `Vector` induction require the goal to inhabit `Type`. For
example, a goal of `Type` itself inhabits `Type(1)` and is too large.
Boolean cases and list induction can also produce small types. They use
the fixed `BoolElim1` and `ListElim1` signatures for this purpose. Adding
general level parameters would require specifying their instantiation,
conversion and encoding; see the [kernel scope](../kernel/RULES.md#intended-scope).

### Choosing a rewrite

For `p : x == y`, `rw(p, d)` changes **all** syntactic occurrences of `x`
in the current goal to `y`, including occurrences in binder domains and
bodies. Matching accounts for bound variables and performs neither
definition unfolding nor β-reduction. Given
`def zero -> Nat { 0 }`, a path starting at `zero` will miss a goal written
using only `0`. Conversion can still see that `zero` and `0` compute alike.
If `v : Vector<T,n>` stays fixed, changing its expected length alone can
make the abstracted goal ill-typed. Use `rewrite(p,B,d)` with an explicit
family or generalize `v` to make the transport precise.

`rw(p,q,d)` first applies `p`, then `q`, then checks `d` at the new goal.
The elaborator transports the proof back in reverse order. A chain adds
one motive and a constant number of `IdElim` applications per path. For
fixed-size goals and paths, the proof syntax grows linearly with the
number of rewrites. Work also depends on the successive goal sizes:
a replacement can itself introduce multiple matches. Export shares
identical subterms. Splitting large chains into named lemmas can reduce
conversion work.

### Files and names

Put each `import name` on its own line before any declarations. Use a
literal space after `import` and the file stem (`id`) alone, without `.proof`,
a semicolon or a trailing comment. The loader trims whitespace and skips
blank lines and whole-line `//` comments. Imports are visited depth first.
Each file must contain complete declarations. By default the checker
collects the files into one nonempty module with no forward references,
cycles or duplicate global names. Use [modular imports](#modular-imports)
to give each file its own scope.

Local names can hide globals; diagnostics in the default mode qualify
hidden names with `global.`. Reusing an active local name is an error.
Before using `+`, `-` or `*`, import its binding or declare it once, as
in `infix + = add`. The target must be an earlier, unambiguous declaration.
Precedence from highest to lowest is `*`, then `+`/`-`, then `==`, then `->`.

Each import closure has limits of 32 files, 256 KiB of UTF-8 input and
32,768 tokens. Expression nesting, local contexts, parameter lists and
argument lists are each limited to 48.
Line and column numbers start at one; columns and zero-based offsets count
bytes. In the default mode the [module limits](../kernel/RULES.md#ordered-modules)
apply to all imported declarations together.

### Offline math imports

`import normalize` first looks for `normalize.proof` beside the importing
project file. If absent, the loader uses the installed
`math/` library. An invalid sibling is an error. Installed modules resolve
their own dependencies without looking in the project. The executable
locates `math/` relative to itself, checks the SHA-256 digest of each
installed source and still checks its proofs. There is no network lookup.

Linked proofs first use the consumer's fixed imports. Only the consumer
can supply `machine`, `spec`, `loops`, `views` and `recursion` in this
mode. After sibling lookup, imports of [components of `machine`](../proof/imports.blood)
reuse its checked declarations. Keep the first import from the generated
graph attachment template, then add any library imports.

The [offline library](../proofcli/library.blood) provides these 59 names:

```text
access addition binary bitfold bits boundary bridge capacity carry combined
compute digits euclidean examples execution flags foundations halves height
index insertion invariants iteration lanes linear logic loops machine
machine_bounds merge mergesort mersenne midpoint normalize order parity
paths permutation polynomial primes probes product radix recurrence
recursion reduction run search sequences slice sorting squares suffix ties
transfer unique unsigned views words
```

### Modular imports

Add `--dag` to a `proof` command to check each file as a separate module.
For example, [combined.proof](../math/combined.proof) imports `examples`
and `bridge`. Both libraries use arithmetic. They also give different
meanings to `Run`, `Fits` and `done`. This declaration takes a sorted run
and constructs an execution result containing its length:

```text
import examples
import bridge

def count_rows(r: mergesort.Run(Record,field)) -> run.Run {
    returned(length(Record,fst(r)))
}
```

In this scope, bare `Run` is ambiguous. Use the defining file's stem to
qualify a name, including a transitive import. The rest of the example
uses `unsigned.Fits` and `midpoint.Fits` for two different bounds, and
`bridge.done` and `binary.done` for a correctness proof and an empty
search result. A bare global is available only when exactly one visible
declaration has that name. A later declaration in the importing file
cannot break a tie. Local binders still have priority over bare globals.

Every file must be named `name.proof` and contain at least one declaration.
Its scope consists of its direct and transitive imports and earlier local
declarations. Importing two siblings in a root gives neither sibling
access to the other. Put each direct import on its own line, once, in
the desired order. Shared dependencies are checked once. Conflicting
imported infix bindings are rejected. The source limits above still
apply to the whole closure. Each file has its own module limits and
the closure also has [graph limits](../kernel/RULES.md#graph-limits).

```sh
bloath proof check math/combined.proof --dag
bloath proof export math/combined.proof --dag --out build/combined.ogs
bloath proof certify math/combined.proof --dag --out build/combined.ogp
bloath proof replay math/combined.proof build/combined.ogp --dag
bloath proof replay build/combined.ogs build/combined.ogp --dag --json
```

With a `.proof` input, `proof replay` reconstructs all dependencies,
statements and transparent definitions. It skips balanced theorem bodies
in **every** file; you can also write `;` in their place.
Standalone Check needs the independently selected `.ogs` and the
matching `.ogp`. Both routes check the entire graph from
scratch. The default `.ocs`/`.ocp` mode and `--dag` are explicit choices;
there is no retry in another mode. Ordinary contract attachments use the
exact ordered suffix described below. Attachments for an oath can import
[private modules](OATHS.md#writing-an-attachment).

In the JSON report, `subject` is the digest of the complete `.ogs`,
`graph.root` is the root module ID, and theorem names start with the
zero-based module index in dependency postorder. The graph contains no
file names. The example checks **365 declarations in 27 modules** with
33,502 serialized nodes, exceeding the single-module limit of 32,768.
See the [wire format](../kernel/RULES.md#graph-framing) and
[independent graph checking costs](../lean/README.md#graph-replay).

### Large naturals

Write an unsigned decimal or hexadecimal literal (`0x2a` and `0X2A` both
mean `42`). The lexer takes all consecutive ASCII letters and digits after
`0x` or `0X`. The entire suffix must be nonempty and valid in base 16.
Signs and `_` separators are outside the literal. Both bases have the
same maximum, `18446744073709551615`. The type `Nat` itself is unbounded.

Values through 64 use `Zero` and repeated `Succ`. This is the limit in
the default flat mode. Larger literals need `--dag` with `bits` imported
directly or transitively, or a linked proof with machine notation.

Run this example with `--dag`:

```sh
bloath proof check math/compute.proof --dag --json
bloath proof export math/compute.proof --dag --out build/compute.ogs
bloath proof certify math/compute.proof --dag --out build/compute.ogp
bloath proof replay build/compute.ogs build/compute.ogp --dag
```

The [computation](../math/compute.proof) proves that the sum of the first
million squares is `333333833333500000`. Expanding a million recursive
calls would exhaust the checker. Instead, [squares.proof](../math/squares.proof)
defines the sum by recursion and proves `6*squares(n) == n*(n+1)*(2*n+1)`
by induction. [Machine bounds](../math/machine_bounds.proof) evaluates
each factor and product at the endpoint and proves the numerator is
strictly below `capacity(63)`. Cancellation identifies the answer.

To try the arithmetic notation, save this as `math/large.proof` and run
`bloath proof check math/large.proof --dag`:

```text
import digits
import polynomial

theorem next -> 1000000+1 == 1000001 { num_add(1000000,1) }
theorem product_at_max -> 1000000*1000001 == 1000001000000 {
    num_mul(1000000,1000001)
}
theorem fits -> Lt(1000001000000,pow2(63)) { num_bound(1000001000000,63) }
theorem step(n: Nat) -> n*(n+1)+2*Succ(n) == Succ(n)*(Succ(n)+1) {
    by_poly
}
```

The [literal elaborator](../proof/numerals.blood) resolves the exact
module identity of [bits.proof](../math/bits.proof) in the import closure.
Renaming a different pair of definitions to `bit0` and `bit1` cannot
select it. For literals above 64, start at zero and read the bits most
significant first. Each digit applies
`bit0(x) = x+x` or `bit1(x) = Succ(bit0(x))`. The linked machine library
provides the same notation through its own pinned prefix.

| Proof expression | Statement produced |
|---|---|
| `num_add(a,b)` | `a+b == c`, where `c` is the literal sum |
| `num_mul(a,b)` | `a*b == c`, where `c` is the literal product |
| `num_lt(a,b)`, `num_le(a,b)` | `Lt(a,b)`, `Le(a,b)` |
| `num_bound(a,k)` | `Lt(a,pow2(k))` for `k ≤ 64` |

The `num_` forms take two literals and build applications of the
[digit lemmas](../math/digits.proof). A false comparison or a result
outside the literal range is refused. Use these lemmas for closed
arithmetic, then `rw` to substitute the results.

For a large division, prove `d*q+r == n`, `Lt(0,d)` and `Lt(r,d)` and
apply [divmod_unique](../math/euclidean.proof). It gives both
`quotient(n,d) == q` and `remainder(n,d) == r`. For a known exact
multiple, `div_exact` and `rem_exact` use just positivity and `d*q == n`.
This keeps the quotient and remainder symbolic throughout checking.

### Checked tactics

All tactics are **untrusted**. They produce ordinary proof terms. The
[Proof Kernel](../kernel/core/) (`oath.core`) checks them from scratch
against the same obligations and limits as handwritten proofs.

Put a tactic where the goal is known. The [elaborator](../proof/elaborate.blood)
recognizes the `by_` and `num_` forms when checked binary digits are in
scope and no global, local or `let` binding has the same name. For a
standalone file use `--dag` and the imports below. Omit parentheses when
there are no arguments.

| Term | Expected goal |
|---|---|
| `by_poly` | With `import polynomial`, a small `Nat` equality built from `0`, `Succ`, addition and multiplication. The [normalizer](../proof/polynomial.blood) distributes products and sorts factors and summands. Large binary literals stay atomic. |
| `by_word` or `by_word(width)` | With `import normalize`, a closed `Nat` equality, `Lt(a,b)`, `Le(a,b)` or `Fits(w,x)`. The optional literal width is 1 to 64, default 64. Every evaluated subexpression must fit. |
| `by_finite` | With `import normalize`, `forall(x: Nat) -> Lt(x,n) -> P` or `Interval(lo,hi,fn(x) => P)`. Use numeral endpoints. The tactic proves the 64-bit word goal `P` at every index in `[0,n)` or `[lo,hi)`. Only `x` may occur free in `P`. The limit is 8,192 cases, subject to proof budgets. |
| `by_finite` in a linked attachment | With [`derive finite`](#linked-proofs-with-derive), `EqualRuns(left,right)` on an inclusive interval `lo..hi` with `hi - lo <= 256`. |
| `by_lanes` | With `import lanes`, combine a sum of two `join` terms or two `pack` terms into a single `join` or `pack` with componentwise sums. |
| `by_lanes(low,high)` | For `slice_bits(i,k,...)` of a `join` at radix `pow2(i)`, prove `Lt(x,pow2(i))` for the low field and `Fits(k,y)` for the high field. For a sum of two joins, bound the field sums. |
| `by_lanes(bounds,index)` | For `lane(b,i,...)` of `pack(b,n,f)`, supply `Bounded(b,n,f)` and `Lt(i,n)`. For a sum of packs, bound `together(f,g)` instead. |

[Word goals](../proof/word_goal.blood) support `add`, `sub`, `mul`,
`quotient`, `remainder`, `capacity`, `pow2`, `band`, `bor`, `bxor`, `bnot`,
`shr`, `shl`, `narrow`, `slice_bits` and `join`. `Lt(x,pow2(k))` checks
the bound directly, even for `k = 64`. The [word normalizer](../proof/word_normalize.blood)
refuses overflow, underflow, zero divisors and out-of-range shifts.
For symbolic [lane equalities](../math/lanes.proof), put the sum or read
on the left. For reads, supply both bounds as proof terms in the order shown.

#### Symbolic word proofs with `by_bv`

`by_bv` recognizes specific [word equalities](../proof/bv.blood). It can
match equivalent spellings of word operations and handle these patterns:

- `import suffix`: a chain of shift-OR steps with shifts 1, 2, 4, … on
  the left and `saturate(w,x,steps)` on the right.
- `import reduction`: masked folds of adjacent fields into `pack`, or
  shift-add reductions with a final low mask or `narrow` to `bit_count(x,0,w)`.
- `import mersenne`: a masked remainder modulo `2^k - 1` for `1 ≤ k < 64`
  equals a `digit_sum` modulo the same divisor. Disjoint copies in a
  masked product can also give a `bit_count`, exact or modulo that divisor.

For packed folds and bit counts, use `by_bv(h)` to supply an input bound
such as `h : Fits(w,x)` when the tactic cannot derive it from the context
or the input expression.

With `import invariants`, `by_bv` also proves `Returns(exact(n),run)` for
supported [guarded straight-line runs](../proof/bv_run.blood). For
`EqualRuns(left,fn(_) => run)`, use `by_bv(p)` with a proof
`p : Finite(exact(n),left)`. The tactic proves that the right run passes
its guards and returns the same `n`.

Here is the complete [ilog attachment](../release-examples/ecosystem/ilog/ilog.proof):

```text
import loops
import invariants
import reduction

attach entry := fn(x,h) =>
    let fit = in_domain64(x,h);
    rw(fit,by_bv(halving_count(64,x,6,fit,refl)))
```

`loops` comes from the linked verifier. `in_domain64` turns the input
domain into a width bound. [halving_count](../math/invariants.proof)
proves that the [reference loop](../release-examples/ecosystem/ilog/reference.blood)
returns `bit_count(saturate(64,x,6),0,64)`. Six doubling steps cover all
64 bits. `by_bv` uses [reduction](../math/reduction.proof) to prove the
same result for the [straight-line implementation](../release-examples/ecosystem/ilog/ilog.blood).

#### Linked proofs with `derive`

The final `goal` module of a linked attachment may contain one `derive`
line. Start it in column one on the line immediately after the last
`import`. Use a space after `derive` and before a shift. Omit semicolons
and trailing comments.

The [elaborator](../proof/derive.blood) uses the attachment's imports to
generate ordinary proof modules. They count toward the same graph limits,
and the kernel checks their proofs. The linked verifier still supplies
the `EqualRuns` goal.

- **`derive double`** supplies `double_loop` and `double_threshold` for a
  loop that doubles a power of two while `size * p < n * q`. For `q = p + 1`,
  [`slots_of`](../release-examples/ecosystem/slots_of/slots_of.proof) uses
  `by_bv(equivalence,saturate(w,x,6))` to match six shift-OR steps to the
  threshold lemma. The proof must establish the product and shift bounds.
- **`derive scale`** supplies `scaled_scan` for a loop that counts set bits
  in a low field and multiplies the count on exit. In
  [`value_size`](../release-examples/ecosystem/value_size/value_size.proof),
  `by_bv(scaled_scan(...))` proves that the multiply, mask and remainder
  compute the same count before scaling by two.
- **`derive finite`** lets `by_finite` compare two guarded, straight-line
  runs for one input on an inclusive literal interval `lo..hi` with
  `hi - lo <= 256`. The optional decimal shift `k` defaults to 0 and
  ranges from 0 to 63. `hi + 2^k` must fit in a `u64`. Each row proves
  agreement for **every** input with the same `x >> k`, including all
  choices of the low bits. If the proof needs a low bit, reduce `k`.

For example, [`frame_samples`](../release-examples/ecosystem/frame_samples/frame_samples.proof)
uses only the upper five bits of a byte. Its 32 rows cover all 256 inputs:

```text
import loops
import normalize
import bitfold
derive finite 3

attach entry := fn(x,h) =>
    let fit = domain_fit(8,255,x,h,bound_fits(8,255,num_bound(255,8)));
    rw(fit,band_fold(8),band_fold(64),by_finite)
```

## Attaching a proof to a Blood function

For a marked function you can put a `.proof` next to the `.blood` file.
See [discovery and precedence](SUPPORT.md#discover-functions-with-oath).
To compare two functions directly, write a single `attach entry`
for both runs as in the [tile example](OATHS.md#direct-blood-reference-oaths).
For a proof against a separately
approved function and domain, see [oath attachments](OATHS.md#writing-an-attachment).
For a caller with read-only inputs, see [reuse a scalar proof](SLICES.md#reuse-a-scalar-proof)
and [compare two slices](SLICES.md#compare-two-slices). Both use the same
proof language and kernel.

For a marked or pinned function, [diagnose](SUPPORT.md#diagnosis-json-v1)
shows the proof roles with a `skeleton` you can paste into the attachment:

```sh
bloath diagnose release-examples/ecosystem/ilog ilog --json
```

The pinned comparison asks for `import loops` and `attach entry := ?`.
Replace `?` with the whole term, including its lambdas. Compare the
[completed proof](../release-examples/ecosystem/ilog/ilog.proof), which
imports more lemmas. To try a draft without replacing that file, pass
`--proof draft.proof` to `diagnose` or `prove`.

For a named function, `--dump-obligations` prints the statements before
proof search. The output is a `.proof` template with a `?` for each body.
Exit 0 here means the complete template was printed. To see the goals
after a successful check, use `--dump` on `prove` or `replay`.

For example, save this as `build/id.blood`:

```rust
fn id(x: u8) -> u8 ensures { r => r == x } { x }
```

Run `bloath prove build/id.blood id --dump-obligations > build/id.proof`.
In the `entry_` body, replace `?` with:

```text
let P = fn(v: Nat) => Holds(same(v,x));
let eq = same_refl(x);
take_yes(True,P,same(x,x),returned(x),fault,eq,done(True,P,x,refl,eq))
```

`eq` establishes both the BIR branch condition and the written promise at
the returned `x`. In the `live_` body, use `pair(refl,refl)`: at zero the
domain and the normal-return test both reduce to `True`. Check the result
with `bloath prove build/id.blood id --proof build/id.proof --budget 0`.

### Short attachments

The verifier already knows the statements. For the `id` example the
entire attachment can be:

```text
attach entry := fn(x,_) =>
    let P = fn(v: Nat) => Holds(same(v,x));
    let eq = same_refl(x);
    take_yes(True,P,same(x,x),returned(x),fault,eq,done(True,P,x,refl,eq))

attach live := pair(refl,refl)
```

Save this as `build/id_short.proof` and run:

```sh
bloath prove build/id.blood id --budget 0 --proof build/id_short.proof \
  --out build/id.ocp --costs --json
bloath replay build/id.blood id build/id.ocp
```

`attach ROLE := TERM` supplies a **complete term**. Include lambdas for
the parameters in the printed signature: here `x` and its unused width
proof `_`. The consumer supplies the expected type, the canonical statement
and its subject-specific label. You can mix explicit and short forms in
the same file. Each role must occur exactly once, in template order.
In an ordinary contract, refer to the earlier theorem by the name you
wrote: `entry` after `attach entry`, or the full `entry_…` label after
an explicit signature.

| Request | Short roles in order | Other obligations |
|---|---|---|
| Contract or scalar oath manifest | `entry`, `live` | Keep `theorem progress` for the Boolean scan or `theorem all_widths` for the published mean when printed. |
| Slice oath manifest | `entry`, `live` | Keep explicit `theorem swap` for the left caller of a [substitution](SLICES.md#substitute-a-helper). |
| Direct Blood reference oath | `entry` | Prove both runs terminate normally and agree on the reference interval. For a [counterexample](OPTIMIZATION.md#faulty-bitmask), prove the reference agrees with itself throughout that interval. |
| [All-input read-only proof](SLICES.md#prove-safety-for-every-represented-length) | `entry` | Prove normal termination on every represented call, including calls to the selected helper. |
| Wrong result under an oath manifest | `domain`, `expected` | Prove the requested input and answer. See the [point example](OATHS.md#refute-a-wrong-result). |
| Trap under an oath manifest | `domain` | The evaluator must confirm the trap. |

Use the shorthand only in the attachment itself. For a graph this means
the final `goal` module. Its imports and earlier roles are in scope;
for example, [the short difference proof](../examples/slices/first_diff_short.proof)
uses `goal.entry` in `live`. A forward reference, a missing helper, an
extra role or an unproved body fails. Standalone `proof` commands,
specifications and imported helpers require ordinary declarations.
`--dump-obligations` always shows the explicit statements so you can
review the obligations before writing a proof.

### A compound precondition

```sh
bloath prove examples/remaining.blood demo.remaining --dump-obligations
```

The [Blood source](../examples/remaining.blood) subtracts two bytes from
60. The `entry_` theorem covers all pairs satisfying their width bounds.
On the `x + y ≤ 60` branch, show `x ≤ 60` and `y ≤ 60 - x`, then restore
both subtractions to prove `(result + x) + y = 60`. The other branch must
exclude the pair safely. The `live_` theorem uses the entry proof at
`(0,0)`. The [restricted version](../examples/restricted.blood) requires
`x ≥ 5` first; its admission witness is `(5,0)`.

For a new function, save the template, replace each `?` with a derivation
and pass the file to `--proof`. Four worked derivations
([original](../examples/remaining.proof), [restricted](../examples/restricted.proof),
[countdown](../examples/countdown.proof), [recede](../examples/recede.proof))
already contain the bodies. Their `entry_KEY` and `live_KEY` placeholders
stand for the two subject-specific names. Run this from the repository
root to copy the names from your build and check all four proofs:

```sh
(
  set -eu
  for stem in remaining restricted countdown recede; do
    target=demo.$stem
    if [ "$stem" = restricted ]; then target=restricted.remaining; fi
    src=examples/$stem.blood
    out=build/$stem
    bloath prove "$src" "$target" --dump-obligations > "$out.goals"
    entry=$(sed -n 's/^theorem \(entry_[0-9a-f]*\).*/\1/p' "$out.goals")
    live=$(sed -n 's/^theorem \(live_[0-9a-f]*\).*/\1/p' "$out.goals")
    sed "s/entry_KEY/$entry/g; s/live_KEY/$live/g" "examples/$stem.proof" > "$out.proof"
    bloath prove "$src" "$target" --proof "$out.proof" --budget 0 \
      --out "$out.ocp" --cache build/cache
    bloath replay "$src" "$target" "$out.ocp"
    bloath prove "$src" "$target" --cache build/cache --budget 0
  done
)
```

`--proof` takes one UTF-8 `.proof` file for one selected `prove` target.
You can name the target or let Bloath discover a single `@oath`
function. The flag bypasses cache reads and automatic proof and
counterexample search. A missing, unfinished or mismatched proof gives
`UNKNOWN`. The verifier checks the attachment against the linked program
before caching the certificate. Multiple marked targets with one explicit
attachment give `UNKNOWN`. Combining `--proof` with `replay` or
`--dump-obligations` is a usage error (exit 2).

The [attachment elaborator](../proof/module.blood) starts with the
[pinned library](BRIDGE.md#what-replay-establishes) and any generated
definitions. Standalone `proof check` lacks this environment. A scan
template shows `visit` in a comment and asks for `progress`. A published
midpoint template asks for `all_widths`.
When the [machine prefix](../math/machine.proof) or its
[loop](../math/loops.proof) or [recursion](../math/recursion.proof) extension is selected, the
attachment also supports compact literals and arithmetic proof expressions.

For a [scalar loop](BRIDGE.md#scalar-loops), the comments identify
the header and the live slots. `entry` has an `Exact` goal; `live` asks
for an admission proof at some finite number of visits. In `countdown`,
the state is one natural, the invariant is `Unit` and the decreasing
measure is the state itself. A bound of 2 visits suffices at input 1:
one subtraction, then an exit test. The step must also satisfy the
linked `ensures` branch on exit. The separate [loop under an oath](OATHS.md#prove-a-loop)
uses a two-cell state and an imported proof of progress.

For [direct recursion](BRIDGE.md#direct-recursion), see
[recede](../examples/recede.proof) for a contract attachment and
[two implementations under one oath](OATHS.md#prove-a-recursive-function) for
modular proofs. Two optional libraries support divide-and-conquer proofs:
[parity](../math/parity.proof) proves strict decrease for `n/2` when
`n > 0` and reconstructs the even and odd indices using `n%2`.
[Recurrence](../math/recurrence.proof) proves monotonicity and both
doubling identities for any `f` satisfying `Series(f)`. Its even proof
first moves the subtracted square to the other side of the identity,
then proves the subtraction is defined and cancels the square.

For explicit theorems keep the exact name and statement. Binder names
can change. Matching compares de Bruijn syntax after sharing identical
subterms, without unfolding definitions. In a single-module contract
attachment, use local `let` bindings for helper proofs and explicit
calls such as `add(x,y)`. Imports, infix declarations,
extra globals and holes are refused. The usual [source limits](#files-and-names)
apply. The printer checks that the template signatures round-trip and
refuses goals that cannot be printed in full.

Only the proof tables are taken from the attachment. The consumer builds
the entire `.ocs` and checks every proof in the `.ocp` from scratch, then
confirms the admission witness in Blood's evaluator. Keep the two files together for
source Replay. The `entry_` and `live_` labels each bind half the subject
digest, which covers the compiler image. Regenerate the template after
rebuilding or changing the program and review any statement changes before
reusing a derivation. For explicit signatures use the commands above
to instantiate `entry_KEY` and `live_KEY` again. Short attachments derive
the new names from the reconstructed statements. The distribution
includes explicit attachments with the labels for its bundled executable.

## Checking a standalone certificate

```sh
bloath proof certify math/sorting.proof --out build/sorting.ocp
bloath proof export math/sorting.proof --out build/sorting.ocs
bloath proof replay math/sorting.proof build/sorting.ocp
bloath proof replay build/sorting.ocs build/sorting.ocp --json
```

The consumer chooses the statements and definitions. Review the `.proof`
source and imports or obtain the `.ocs` specification from a trusted source.
Checking against `.proof` source skips theorem bodies; they can be replaced by `;`.
`check`, `export` and `certify` require actual bodies. Checking against `.ocs` uses
only that file, the certificate and the checker. A digest identifies the
exact ordered statement graphs, including names and definitions. A checksum
detects corruption. The [kernel](../kernel/RULES.md#ordered-modules) checks
every term even if both digests match.

For example, run `proof certify` on the completed `next_right` from the tutorial. Then
replace its entire body, including braces, with `;` to make a specification:

```text
import foundations
theorem next_right(n: Nat) -> n + 1 == Succ(n);
```

The induction proof and the proof using `add_succ` produce different
certificates for the same theorem. Both certificates check against this
file. `proof check` on the specification alone reports an open goal.
Changing `1` to `2` in the specification invalidates both certificates.

Use `--json` last. Exit `0` means success, `1` means a refused judgment,
malformed proof or open goal, and `2` means a usage or file error. A refusal
may indicate a resource limit; it does not prove a negation. `goals` stops
at the first unsolved obligation.

## Inspect proof costs

```sh
bloath proof check math/addition.proof --costs
bloath proof check math/combined.proof --dag --costs --json > build/costs.json
```

Use `--costs` with `proof` commands, `oath`, `prove`, `replay` or `equiv`.
`--dump-obligations` only prints a template, so it cannot be combined with
`--costs`. With `--json`, the optional `costs` object has two parts:

- `checking` describes **one successful check of the final module or
  graph**. `modules[i].declarations[j]` uses zero-based indices in the
  checked tables. Each declaration includes its name and `statement_nodes`,
  `definition_nodes` and `proof_nodes`. For a successful `oath` the graph
  is the specification. An OCV1 violation has no proof tables to profile.
- `elaboration` is an array of passes. `source` includes bodies;
  `statements` skips theorem bodies in `.proof` sources. Standalone Check against
  `.ocs` or `.ogs` has an empty array. Linked checks label the passes
  they actually run: `specification`, `attachment`, `callee`, with `left `
  or `right ` prefixes for comparisons. Source Replay can still elaborate
  the specification. Source module names identify files or reserved roles
  such as `spec` and `goal`. Checked graph indices identify the final
  order after composition. Supplied prefixes use `reserved_nodes` without
  charging source fuel for their declarations.

Each pass, module and declaration has a `work` record. `fuel` is the sum
of `synthesis_fuel`, `conversion_fuel` (including reduction and substitution)
and `traversal_fuel` (source operations such as rewriting). `nodes` counts
table entries. `peak_nodes` measures the largest live arena, including
the prefix; take the maximum across declarations. `arena_nodes_remaining`
is the space above that peak. `fuel_remaining` and `nodes_remaining` are
balances after the row, within the module for a declaration. A module
starts with at most 2,000,000 ticks and 32,768 nodes, further bounded by
the graph balance. A graph has 16,000,000 ticks and 262,144 nodes. The
live arena holds 65,536 nodes.

The [observer](../proof/costs.blood) rechecks declarations in order after
ordinary verification and compares the totals with that check. The
numbers describe proof work, excluding linking, proof search, the evaluator
and the observer's own extra pass. Whole-process timings with `--costs`
include additional work. Reports stay out of statements, certificates, oath hashes and caches.

## Following the sorting proof

1. [Sequences](../math/sequences.proof) defines a chain of nondecreasing
   keys. `Stable` requires *the entire ordered list of records* selected by
   every key to be preserved. Equal counts alone would allow ties to reverse.
2. [Merge](../math/merge.proof) uses two nested list inductions. When a
   right head moves before the left run, its key is strictly smaller, so
   that bucket is empty on the left. This proves `merge_bucket`.
3. [Insertion](../math/insertion.proof) defines insertion directly and
   proves a local refinement to merging a singleton. [Merge sort](../math/mergesort.proof)
   independently carries adjacent sorted runs through a [binary counter](../math/carry.proof).
   Sortedness is part of the type of each run. Each recursion consumes a
   list constructor; carries recurse on fewer slots.
4. [Uniqueness](../math/unique.proof) uses only the specification. A smaller
   head key on either side would give a nonempty bucket opposite an empty
   one. The equal head key identifies the complete first record. Cancel it
   and use induction. [Equivalence](../math/sorting.proof) follows pointwise.
5. [Permutation](../math/permutation.proof) proves that insertion respects
   every small relation closed under identity, cons, adjacent swap and
   composition. Instantiate with equality of lengths or sums of arbitrary
   weights. Transport the result to merge sort using equivalence. There is
   no assumption of decidable record equality.

[Ties](../math/ties.proof) checks distinct payloads at one key across a run
boundary. [Paths](../math/paths.proof) illustrates a separate use of the
language: a dependent motive that varies with both the endpoint and the
proof of equality, and congruence between different fibers.

## Reading the binary search and index proofs

For the linked Blood implementation, see [binary search on slices](SLICES.md).
The following proofs work directly on mathematical lists. The linked search
uses the same linear reference for its sorted-input guarantee.

```sh
bloath proof check math/search.proof
bloath proof check math/access.proof
bloath proof check math/probes.proof
bloath proof check math/index.proof
bloath proof check math/examples.proof
```

For `lower_bound` the passing prefix has keys `< target`; for `upper_bound`
it has keys `<= target`. Both ranks are gaps, so `length(xs)` is a valid
answer. The [linear reference](../math/linear.proof) counts passing heads
until the first failure. The [binary program](../math/binary.proof) chooses
one pivot, compares once and continues on one of the two remaining lists.
It returns a rank together with the visited intervals and outcomes.

- [Midpoint](../math/midpoint.proof) walks a nonempty interval to its
  middle. The decomposition recovers the original interval. For `n+1`
  records, the left and right lengths sum to `n`, and the left is equal to
  the right or larger by one. Both children are strictly shorter.
- `Trace` requires each recorded focus to reconstruct the current interval,
  both decreases, the correct decision, the rank update, and an empty
  interval at the end. `binary_safe` proves it for the actual computation.
  [Access](../math/access.proof) proves the validity of the pivot offset,
  both ranks even without sortedness, and the two partition implications
  at every existing index of a sorted input.
- [Boundary](../math/boundary.proof) proves any valid trace for a downward
  closed test on a sorted list has the linear rank. [Search](../math/search.proof)
  applies this twice, with precise inequalities on each side.
- [Capacity](../math/capacity.proof) proves `capacity(h) + 1 = 2^h`.
  [Height](../math/height.proof) shows that `height(n)` is the least `h`
  with `n + 1 <= 2^h`. A nonempty interval
  fitting level `h+1` has both children fitting level `h`. This prevents
  premature termination and gives the exact upper bound **ceil(log₂(n+1))**.
  The always-left path attains it. `lower_sharp` uses target zero;
  `upper_sharp` uses a constant positive key and target zero.
- One comparison means one application of the pivot test. `comparisons`
  counts the actual trace, with one event per nonempty step. The two
  [tie examples](../math/probes.proof) cost two and one respectively.
  Computing lengths, walking linked lists, evaluating keys, unary arithmetic,
  materializing traces and extracting the slice are outside this metric.
  **The logarithmic bound applies only to comparisons.**
- [Slice](../math/slice.proof) uses only sortedness and the partitions to
  identify `[lower, upper)` with the equal-key bucket. [Index](../math/index.proof)
  stores the key and a sorted run. `lookup_build_index` and `lookup_insertion`
  compose this result with stability. Both return the exact filtered list
  of **original records**, including repeated keys in input order.
  `index_substitution` proves equality of lookup results for each query
  without comparing the proofs of sortedness inside the two dependent pairs.
  See the [worked example](../math/examples.proof) with two different payloads.

## Checking defective implementations

The three `counter_*.proof` files are valid modules. Each contains defective
code, checks what the code computes, and proves a specific requested law
would imply `Void`. A [separate test](../proofcli/counter_tests.blood)
then attempts to pass the observation off as a proof of that law. It
requires a source type error and a kernel type error even after rebuilding
the specification, certificate and both digests. A timeout, malformed file
or fuel refusal fails this test.

| Module | Examples and failed obligations |
|---|---|
| [Sorting](../math/counter_sorts.proof) | Coalescing `[1,1]` loses a copy. Strict insertion and right-first merging reverse distinct tied payloads. Fabricated zeroes preserve sortedness and length but change counts. Discarding a merge tail loses a record. |
| [Search](../math/counter_search.proof) | For `[1,1]` and query `1`, the correct ranks are `0` and `2`; swapped tie rules or an early hit get them wrong. Keeping a pivot can leave a singleton unchanged. Rank `1` is invalid on `[]`. Two probes exceed `ceil(log₂ 2)`; suppressing both events also invalidates the trace. |
| [Index](../math/counter_index.proof) | Subtracting one from the exclusive upper rank drops the last of two matching payloads. |

```sh
blood test proofcli --engine native --timeout 120
bloath proof check math/counter_index.proof
```

There are 14 constructive `refute_*` theorems for these 13 false
propositions: hiding the probes violates both `honest_count` and the execution
relation (`refute_hidden_trace`). The [Lean tests](../lean/Tests.lean)
also encode all 13 in valid frames and check for a conversion
mismatch with fuel left.

## Boundaries of the proof language

See the [intentional omissions](../kernel/RULES.md#intended-scope) for
universe levels, equality and inductive families. A `proof` command checks
the chosen mathematical definitions and statements. For a Blood function,
use `prove` or `replay` to [derive the statements from linked BIR](BRIDGE.md).
Both routes use the same `oath.core` rules. Giving two definitions the same
name cannot establish that they behave alike.
