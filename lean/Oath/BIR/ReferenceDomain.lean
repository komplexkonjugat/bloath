import Oath.BIR.Computation

/- A bounded word domain belongs to the consumer. Recover the short-circuit
   tests and their denial edges independently from the reference link. Do
   this in contract mode: an ordinary fault or a callee's failed precondition
   cannot stand in for refusal by the selected entry. -/
namespace Oath.BIR.Reference

structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Interval.inside (d : Interval) (x : Nat) := decide (d.lo ≤ x) && decide (x ≤ d.hi)

inductive Front where
  | other
  | denied
  | branch (c : Test) (yes no : Front)
  deriving DecidableEq

namespace Front

def tree : Tree → Front
  | .branch c t f => .branch c (tree t) (tree f)
  | .denied => .denied
  | _ => .other

def path : Structured.Path → Front
  | .branch c t f => .branch c (path t) (path f)
  | .denied => .denied
  | _ => .other

def calls : Calls.Path → Front
  | .branch c t f => .branch c (calls t) (calls f)
  | .denied => .denied
  | _ => .other

def read : Computation → Front
  | .scalar t => tree t
  | .loop b => tree b.initial
  | .structured p => path p
  | .calls b => if b.pre.isNone then calls b.entry else .other

def refuses (x : Nat → Nat) : Front → Bool
  | .other => false
  | .denied => true
  | .branch c t f => if c.eval x then t.refuses x else f.refuses x

theorem tree_sound {t : Tree} (h : (tree t).refuses x = true) :
    t.run x emptyValues more = .denied := by
  induction t with
  | branch c t f a b =>
    change (if c.eval x then _ else _) = true at h
    rw [Tree.run]
    split
    · exact a (by simpa [Test.eval, *] using h)
    · exact b (by simpa [Test.eval, *] using h)
  | denied => rfl
  | _ => contradiction

theorem path_sound {t : Structured.Path} (h : (path t).refuses x = true) :
    t.eval x k emptyValues more = .denied := by
  induction t with
  | branch c t f a b =>
    change (if c.eval x then _ else _) = true at h
    rw [Structured.Path.eval]
    split
    · exact a (by simpa [Test.eval, *] using h)
    · exact b (by simpa [Test.eval, *] using h)
  | denied => rfl
  | _ => contradiction

theorem calls_sound {t : Calls.Path} (h : (calls t).refuses x = true) :
    t.run pair x more = .denied := by
  induction t with
  | branch c t f a b =>
    change (if c.eval x then _ else _) = true at h
    rw [Calls.Path.run]
    split <;> first | exact a (by simpa [*] using h) | exact b (by simpa [*] using h)
  | denied => rfl
  | _ => contradiction

theorem sound {t : Computation} (h : (read t).refuses x = true) :
    (t.run x 0).excluded = true := by
  have deny : t.run x 0 = .denied := by
    cases t with
    | scalar _ | loop _ => exact tree_sound h
    | structured _ => exact path_sound h
    | calls b =>
      cases e : b.pre with
      | some _ => simp [read,e,refuses] at h
      | none =>
        simp only [read,e,Option.isNone_none,↓reduceIte] at h
        simp only [Computation.run,Calls.Body.run,e,Option.map_none,Option.getD_none,↓reduceIte]
        rw [calls_sound h]
        rfl
  rw [deny]
  rfl

-- A scalar walk folds literal branches. Visits and calls retain the
-- Boolean join generated for &&, including the dead continuation.
def denial : Front → Bool
  | .denied | .branch (.lit false) _ .denied => true
  | _ => false

theorem denial_sound {t : Front} (h : t.denial = true) : t.refuses x = true := by
  unfold denial at h
  split at h <;> first | rfl | contradiction

def accepts (d : Interval) (ty : Ty) (t : Front) : Bool :=
  let low := Test.le (.lit d.lo) (.input 0)
  let high := Test.le (.input 0) (.lit d.hi)
  let full := d.hi + 1 == 2^ty.bits
  (ty != .i64 && d.lo == 0 && full) ||
  match t with
  | .branch a yes no =>
    no.denial && ((ty != .i64 && d.lo == 0 && a == high) ||
      (a == low && (full || match yes with
        | .branch b _ rest => b == high && rest.denial
        | _ => false)))
  | _ => false

theorem outside {d : Interval} {t : Front} (h : accepts d ty t = true)
    (repr : x < 2^ty.bits) (out : d.inside x = false) : t.refuses (inputs x 0) = true := by
  have full : d.hi + 1 = 2^ty.bits → x ≤ d.hi := by omega
  have clash : ¬ (d.lo ≤ x ∧ x ≤ d.hi) := by
    rintro ⟨a,b⟩
    simp [Interval.inside,a,b] at out
  unfold accepts at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨_,z⟩,m⟩ | h
  · exact (clash ⟨by omega,full m⟩).elim
  cases t with
  | other | denied => contradiction
  | branch a yes no =>
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨reject,h⟩ := h
    have right := denial_sound (x := inputs x 0) reject
    rcases h with ⟨⟨_,z⟩,rfl⟩ | ⟨rfl,h⟩
    · have bad : ¬ x ≤ d.hi := fun u => clash ⟨by omega,u⟩
      change (if decide (x ≤ d.hi) then _ else _) = true
      simpa [bad] using right
    · change (if decide (d.lo ≤ x) then _ else _) = true
      split
      · rename_i e
        have bad : ¬ x ≤ d.hi := fun u => clash ⟨of_decide_eq_true e,u⟩
        rcases h with m | h
        · exact (bad (full m)).elim
        cases yes with
        | other | denied => contradiction
        | branch b _ rest =>
          simp only [Bool.and_eq_true,beq_iff_eq] at h
          obtain ⟨rfl,r⟩ := h
          change (if decide (x ≤ d.hi) then _ else _) = true
          simpa [bad] using (denial_sound (x := inputs x 0) r)
      · exact right

end Front

def domain (p : Program) (d : Interval) (ty : Ty) :=
  (Computation.recover p .contract).any fun t => Front.accepts d ty (Front.read t)

theorem excluded (h : domain p d ty = true) (repr : x < 2^ty.bits) (out : d.inside x = false) :
    Completes p .contract (inputs x 0) .denied := by
  unfold domain at h
  cases e : Computation.recover p .contract with
  | none => simp [e] at h
  | some t =>
    simp only [e,Option.any_some] at h
    have deny := Front.outside h repr out
    apply Computation.denied (c := none) (Computation.matched e)
    apply Front.sound
    cases t with
    | calls b =>
      cases eq : b.pre with
      | some _ => simp [Front.read,eq,Front.refuses] at deny
      | none => simpa [Computation.check,Front.read,Calls.Body.check,eq] using deny
    | _ => exact deny

end Oath.BIR.Reference
