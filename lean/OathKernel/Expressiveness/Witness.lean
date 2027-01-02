import OathKernel.Job

/- A single consumer frame. Node 0 is the closed identity nil and node 1
   is truth. Each observation universally closes its value parameters.
   The proof suffix is separate, including all substitution certificates. -/
namespace OathKernel.Expressiveness

set_option backward.match.sparseCases false

structure Witness where
  rows : List Row
  proofRows : List Row

namespace Witness

def pin (w : Witness) := Job.singlePin w.rows
def payload (w : Witness) := Job.singleProof w.proofRows

def ticks (w : Witness) :=
  GraphCheck.scopeCharge 0 0 +
    GraphCheck.publicCharge 0 w.rows.length (w.rows.length - 1) 0 + w.proofRows.length

abbrev Replays (w : Witness) :=
  (GraphCheck.checkGraph w.ticks w.pin w.payload).map Job.readResult = some (w.rows, [])

theorem checked {w : Witness} (ok : w.Replays) :
    ∃ e, GraphCheck.checkGraph w.ticks w.pin w.payload = some e ∧
      e.last.frame.publicRows = w.rows ∧ e.residual = [] := by
  obtain ⟨e, run, eq⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨e, run, Prod.mk.inj eq⟩

theorem sound {w : Witness} (ok : w.Replays) (η : Relations) : Claim w.rows η := by
  obtain ⟨e, run, same, closed⟩ := checked ok
  exact same ▸ GraphCheck.graph_closed run closed η

end Witness

-- Local node, plug and fact numbers each start at zero. The public
-- request (17) and the final answer (31) occupy none of these numbers.
namespace Wire

def variableAt (i : Nat) : Row := {op := 1, a := i}
def pair (x y : Nat) : Row := {op := 2, a := x, b := y}
def lhs (x : Nat) : Row := {op := 3, a := x}
def rhs (x : Nat) : Row := {op := 4, a := x}
def equal (x y : Nat) : Row := {op := 9, a := x, b := y}
def both (x y : Nat) : Row := {op := 10, a := x, b := y}
def implies (x y : Nat) : Row := {op := 12, a := x, b := y}
def allOf (x i : Nat) : Row := {op := 13, a := x, b := i}
def atom (x k : Nat) : Row := {op := 15, a := x, b := k}
def plug (x y i arg : Nat) : Row := {op := 20, a := x, b := y, c := i, d := arg}
def liftPlug (x y l : Nat) (r : Nat := 0) (s : Nat := 0) : Row :=
  {op := 21, a := x, b := y, c := l, d := r, e := s}
def generalize (goal fact i : Nat) : Row := {op := 48, a := 1, b := goal, c := fact, e := i}

def close (nodes : List Row) (root : Nat) (proof : List Row) (answer : Nat) : Witness :=
  ⟨[{op := 0}, {op := 7}] ++ nodes ++ [{op := 17, a := 1, b := root}],
    proof ++ [{op := 31, a := answer}]⟩

end Wire
end OathKernel.Expressiveness
