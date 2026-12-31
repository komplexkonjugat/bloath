import OathKernel.Reachable

namespace OathKernel.GrantControl

set_option backward.match.sparseCases false
set_option maxHeartbeats 700000

def heads : List Row := [{op:=0},{op:=7},{op:=9}]
def query : Row := {op:=17,a:=1,b:=2}
def outer := heads ++ [query]
def inner := heads ++ [{op:=16,a:=2},query]
def base := add (add (add #[] .nil) .top) (.eq 0 0)
def goal0 := goal base #[] 1 2 0
def goal1 := goal base #[⟨2,0⟩] 1 2 0
def reflRow : Row := {op:=36,a:=1,b:=2}
def grantRow : Row := {op:=32,a:=1,b:=2}
def start := certificate outer [reflRow,closeRow 0]
def localProof (r : Row) := certificate inner [r,reflRow,closeRow 1]
def flat (r : Row) := certificate outer
  ([reflRow] ++ (if r.op = 32 then [] else [r]) ++
    [reflRow,closeRow (if r.op = 32 then 1 else 2)])
def route : ImportMap := fun _ => .proved 1 0

theorem grant_control :
    Accepted (statement outer) start goal0 0 1 ∧
    Wired base #[] #[⟨2,0⟩] [⟨0,1,2,0⟩] route ∧
    Accepted (statement inner) (localProof grantRow) goal1 0 2 ∧
    Accepted (statement inner) (localProof reflRow) goal1 0 2 ∧
    (localProof grantRow).length = 110 ∧ (localProof reflRow).length = 110 ∧
    payloadCost route (statement inner) (localProof grantRow) = 1 ∧
    payloadCost route (statement inner) (localProof reflRow) = 2 ∧
    Accepted (statement outer) (flat grantRow) goal0 0 2 ∧
    Accepted (statement outer) (flat reflRow) goal0 0 3 ∧
    (flat grantRow).length = 97 ∧ (flat reflRow).length = 110 := by
  refine ⟨⟨rfl,rfl,rfl⟩,?_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  intro i c e
  cases i with
  | zero => cases e; exact ⟨rfl,List.mem_cons_self⟩
  | succ i =>
    have a := (Array.getElem?_eq_some_iff.mp e).1
    exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ a))

end OathKernel.GrantControl
