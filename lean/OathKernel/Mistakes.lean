import OathKernel.SetLittlestone

/- The singleton-instance specialization of Theorem 12. The horizon is
   explicit: the lower bound is attained within T rounds, even when T
   is smaller than the dimension. The learner sees every feedback set. -/
namespace OathKernel.Feedback

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

variable {m w k n : Nat} {p q : Face m} {M : Matrix w m}
  {H : List (Matrix w m)}

abbrev Predictor (w m : Nat) := List (Face m) → Matrix w m

def realizable (H : List (Matrix w m)) (qs : List (Face m)) :=
  ∃ M ∈ H, ∀ q ∈ qs, Hit q M

theorem next_real (q : Face m) (qs : List (Face m)) :
    realizable H (q::qs) ↔ realizable (retain H q) qs := by
  simp only [realizable,retain,List.mem_filter,hits_bit,List.forall_mem_cons,and_assoc]

def errors (P : Predictor w m) : List (Face m) → Nat
  | [] => 0
  | q :: qs => errors (fun xs => P (q::xs)) qs + if hitsBit q (P []) then 0 else 1

theorem errors_length (P : Predictor w m) (qs : List (Face m)) :
    errors P qs ≤ qs.length := by
  induction qs generalizing P with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [errors,List.length_cons]
    apply Nat.add_le_add (ih _)
    split <;> decide

theorem force_mistakes {t : MistakeTree w m} (u : Legal H n t) (P : Predictor w m) :
    ∃ qs, qs.length = n ∧ realizable H qs ∧ errors P qs = n := by
  induction n generalizing H t P with
  | zero =>
    obtain ⟨M,a⟩ := Legal.nonempty u
    exact ⟨[],rfl,⟨M,a,fun _ e => by contradiction⟩,rfl⟩
  | succ n ih =>
    cases t with
    | leaf => exact False.elim u
    | node edge child =>
      let q := edge (P [])
      obtain ⟨miss,v⟩ := u (P [])
      obtain ⟨qs,e,l,a⟩ := ih v (fun xs => P (q::xs))
      refine ⟨q::qs,congrArg Nat.succ e,(next_real ..).mpr l,?_⟩
      rw [errors,a,ite_eq_right (fun h => miss ((hits_bit ..).mp h))]

def onlineMatrix (w k : Nat) (p : Face m) : Predictor w m
  | [] => recommend w k p
  | q::qs =>
    if hitsBit q (recommend w k p)
    then onlineMatrix w k (meet p q) qs
    else onlineMatrix w (k-1) (meet p q) qs

theorem online_budget (h : Models H p) (e : Enough w (k+1) p) {qs}
    (l : realizable H qs) : errors (onlineMatrix w k p) qs ≤ k := by
  induction qs generalizing k p H with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    obtain ⟨M,t,a⟩ := (next_real ..).mp l
    obtain ⟨right,models⟩ := h.intersection e.width ⟨M,t⟩
    have next : realizable (retain H q) qs := ⟨M,t,a⟩
    rw [errors,onlineMatrix]
    split
    next hit =>
      simp only [onlineMatrix,hit,ite_true,Nat.add_zero]
      exact ih models (narrower e (meet_left p q)) next
    next miss =>
      have result := (recommend_good e).2 _ (meet_left p q)
        (fun v => miss ((hits_bit ..).mpr (v.undo right)))
      simp only [onlineMatrix,miss]
      cases k with
      | zero => exact result.elim
      | succ k => exact Nat.succ_le_succ (ih models result next)

def Optimal (H : List (Matrix w m)) (T n : Nat) :=
  (∃ P : Predictor w m, ∀ qs, qs.length ≤ T → realizable H qs → errors P qs ≤ n) ∧
  (∀ P : Predictor w m, ∃ qs, qs.length ≤ T ∧ realizable H qs ∧ n ≤ errors P qs)

theorem raman_twelve (pos : 0 < w) (p : Face m) (T : Nat) :
    Optimal (hypotheses w p) T (min T (SetLittlestoneDim (hypotheses w p))) := by
  have init := initial w p
  let d := SetLittlestoneDim (hypotheses w p)
  have e : Enough w (d+1) p := (dimension_spec init pos _).mpr (Nat.lt_succ_self _)
  refine ⟨⟨onlineMatrix w d p,fun qs le l =>
    Nat.le_min.mpr ⟨Nat.le_trans (errors_length ..) le,online_budget init e l⟩⟩,fun P => ?_⟩
  obtain ⟨t,a⟩ := (greatest_depth init pos (min T d)).mpr (Nat.min_le_right ..)
  obtain ⟨qs,j,l,r⟩ := force_mistakes a P
  exact ⟨qs,Nat.le_trans (Nat.le_of_eq j) (Nat.min_le_left ..),l,Nat.le_of_eq r.symm⟩

end OathKernel.Feedback
