# Boolean proof production

`oath_prover` is an optional Blood library for small circuits. Neither
the verifier nor `oath_kernel` depends on it. The linked midpoint proofs
do not use it.

The consumer supplies a [circuit](circuit.blood) in wire order, with
constants 0 and 1 followed by the inputs and then `ite` gates. `safe` and
`normal` select wires. `goal.statements()` generates the following two
obligations over the original circuit:

```text
safe : Π (v : Nat → Bool). Id Bool (safe_wire v) True
live : Σ (v : Nat → Bool). Id Bool (normal_wire v) True
```

Only the first `inputs` indices of `v` are read. Every assignment of
those bits extends to a valuation. Safety must hold for every assignment;
one satisfying assignment suffices for `normal`.

The [search](search.blood) records ordered decision diagram operations.
The [compiler](compile.blood) turns the Apply steps into equality proofs:
at a split, abstract the top bit in the three operands and the result,
then use `BoolElim` with the high and low proofs. Each gate transports
the resulting equality along the incoming wire equalities. There is no
case split on an input unrelated to the step. The normal witness is a
function built with `NatElim`; the kernel computes the actual output
at that valuation. Two definitions and three helper lemmas are checked
anew in the same seven-declaration module.

The consumer can generate its module specification before search. Given a proposed
diagram `d`, build and replay an OKP1 certificate through `oath_kernel`:

```blood
let m = goal.statements()?
let terms = goal.compile(d)?
let bytes = oath.proof.module_cert(m,terms)?
let usage = oath.proof.replay_module_cert(m,bytes.view_of())?
```

`compile` and `module_cert` only produce candidate bytes; `replay_module_cert`
checks the OKP1 certificate through `oath_kernel.check_job`. Neither diagram
data nor a proposed witness can choose the statements. A different valid
witness changes the OKP1 certificate alone. An exhausted search or failed
replay is inconclusive.
Search accepts at most 32 input bits. The compiler bounds its fork and
step tables at 8,192 entries each, and standard core limits apply to
the resulting module.

## Measured limits

Run the [small cases](compile_tests.blood) on either engine and the
[scaling tests](../integration/circuit_tests.blood) natively:

```sh
blood test prover --engine vm -k OBDD
blood test prover integration --engine native -k OBDD
```

The VM charges cumulative allocations and has a separate 64 MiB cap.
The scaling tests check exact sizes and usage through the first refusal.
Parity folds XOR over `n` bits to produce `x`, then proves `ite(x,x,True)`
with a witness for `x`. Addition compares the low `n` bits of `a+b` and
`b+a` using interleaved pairs of input bits and supplies a witness for
carry out. Nodes count statements, definitions and proof bodies.

The scaling tests in `integration/circuit_tests.blood` check sizes and
limits directly against the 620-line `oath_kernel` via OKP1 replay.
Historical measurements from the removed legacy checker are omitted here
pending re-measurement on the 620-line kernel.
