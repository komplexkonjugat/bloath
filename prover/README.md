# Boolean proof production

`oath_prover` is an optional Blood library for small Boolean circuits.
It uses `oath_declarative` and `oath_kernel`. The verifier and kernel
have no dependency on diagram search.

The consumer supplies a [circuit](circuit.blood) in wire order. Wires 0
and 1 are constants, followed by the inputs and then conditional gates.
`goal.statements()` constructs two obligations over the original wires:

* **Safety:** every assignment makes `safe` true.
* **Liveness:** some assignment makes `normal` true. An excluded input
  can be safe without providing this admission witness.

Each input is a separate tree variable. An empty tree denotes false and
any pair denotes true, so the two constructors cover every bit assignment.
The public frame joins the two obligations and records the complete
wiring, including unused gates and the two output indices. It has no
grants. A consumer can encode its OKS1 statement before search begins.

## Produce and replay a certificate

Given a consumer goal and a proposed diagram `d`, choose detached OKP1
or standalone OKC1. Both formats use the same public statement:

```blood
let m = goal.statements()?
let detached = goal.compile(d)?
let standalone = goal.compile(d,.OKC1)?
assert m.replay(m.expected,oath_kernel.WORK_CAP,detached,.OKP1)
assert m.replay(m.expected,oath_kernel.WORK_CAP,standalone,.OKC1)
```

The [search](search.blood) records Apply steps on ordered binary decision
diagrams. The [proof producer](apply.blood) proves each split by analyzing
the two constructors of its first input bit. Earlier equations supply
both branches. The [compiler](compile.blood) transports those equalities
through the original gates and separately proves the normal result by
evaluating the circuit at the proposed assignment. The diagram and
assignment affect only the proof. Compilation and replay each require
a fresh, closed kernel check. Exhaustion or refusal leaves the goal
`UNKNOWN`.

The separate [append example](append.blood) uses a paramorphic fold to
preserve the elements in order and proves the length law by induction.

## Limits and tests

Search supports up to 32 inputs. Compilation accepts at most 8,192
forks and 8,192 steps. The public statement and private proof share a
65,535-row frame limit. The [integration tests](../integration/circuit_tests.blood)
measure the following two families with the native engine:

| Circuit family | Largest accepted width | Rows | Ticks | First refusal |
|---|---:|---:|---:|---:|
| Parity implies itself | 29 inputs | 61,972 | 62,384 | 30 inputs |
| Ripple addition commutes | 9 bits per operand | 57,576 | 58,250 | 10 bits per operand |

Parity uses the XOR result as the normal output. Addition interleaves
operand bits, compares the low sum bits and supplies a carry-out
admission witness. These limits apply to these circuits and wire orders.

```sh
blood test prover --engine native
blood test integration --engine native -k OBDD --show-output
```

Set `OATH_PROVER_OUT` to an existing directory to retain the integration
certificates, OKS1 statements and compact replay streams.
