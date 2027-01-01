import Oath.BIR.Generic.CallEquiv
import Oath.BIR.Generic.Refuse

/- A requested recursive reply is mandatory on the selected path.
   Neither a later return nor another sibling can turn a failed reply
   into success. The rank, when used, belongs to the proof of that path. -/
namespace Oath.BIR.Generic.Recursion
open Scalar
set_option backward.match.sparseCases false

def first (x : Inputs) : Path → Option Nat
  | .guard _ c t => if c.eval x then first x t else none
  | .branch _ c t f => if c.eval x then first x t else first x f
  | .enter _ e _ => some (e.arg.eval x)
  | _ => none

theorem demanded (edge : first x t = some n) (bad : more n = Reply.fault) :
    observe mode pair x more t = .fault := by
  induction t with
  | guard _ _ _ ih =>
    rw [first] at edge
    rw [observe]
    split at edge
    · rw [ite_eq_left (by assumption)]; exact ih edge
    · contradiction
  | branch _ _ _ _ ih jh =>
    rw [first] at edge
    rw [observe]
    split at edge
    · rw [ite_eq_left (by assumption)]; exact ih edge
    · rw [ite_eq_right (by assumption)]; exact jh edge
  | enter =>
    cases edge
    rw [observe,bad]
  | _ => contradiction

def Meets (post : Nat → Nat → Nat → Prop) (n : Nat) : Reply → Prop
  | .ok a b => post n a b
  | _ => False

def Progress (mode : Mode) (b : Body) (inv : Nat → Prop) (rank : Nat → Nat)
    (post : Nat → Nat → Nat → Prop) :=
  ∀ n more, inv n → (∀ j, inv j → rank j < rank n → Meets post j (more j)) →
    Meets post n (observe mode b.pair (fun _ => n) more b.step)

theorem Progress.bound (h : Progress mode b inv rank post) (k : Nat) (ok : inv n)
    (less : rank n < k) : Meets post n (recur mode b.pair b.step k n) := by
  induction k generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ less)
  | succ k ih =>
    apply h _ _ ok
    exact fun _ valid lt => ih valid (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ less))

theorem Progress.decreases (h : Progress mode b inv rank post) (ok : inv n)
    (edge : first (fun _ => n) b.step = some j) : rank j < rank n := by
  let probe := fun i => if rank i < rank n then recur mode b.pair b.step (rank n) i else .fault
  have good := h n probe ok (fun i valid lt => by
    unfold probe; rw [ite_eq_left lt]; exact h.bound _ valid lt)
  by_cases lt : rank j < rank n
  · exact lt
  · have bad : probe j = .fault := ite_eq_right lt
    rw [demanded edge bad] at good
    contradiction

theorem nondecreasing (ok : inv n) (edge : first (fun _ => n) b.step = some j)
    (bad : rank n ≤ rank j) : ¬ Progress mode b inv rank post :=
  fun h => Nat.not_lt_of_ge bad (h.decreases ok edge)

-- A self edge at the same argument exhausts every finite depth. This
-- failure is independent of the rank attempted by the proof author.
theorem unchanged {b : Body} (entry : first x b.entry = some n) (again : first (fun _ => n) b.step = some n)
    (k : Nat) : b.run mode x k = .fault := by
  have missing : recur mode b.pair b.step k n = .fault := by
    induction k with
    | zero => rfl
    | succ k ih => exact demanded again ih
  rw [Body.run,demanded entry missing]; rfl

theorem sibling (h : Valid x s) (small : Fits ty a b) (tail : Tail) (d : Nat)
    (other : j ≠ .reg d) :
    (realize (extend a (if isPair ty then b else 0) x) tail (bindResult ty s d)).frame.get j =
      (realize x tail s).frame.get j := by
  rw [(bind_result h small tail d {memory := .empty}).2.1]
  simp only [Stack.write,Frame.write,ite_eq_right other,reduceCtorEq,ite_false]

theorem wrong_caller {s : State} {id : Nat} (saved : s.saved = caller :: rest)
    (site : fetch p ⟨caller.id,caller.frame.block,caller.frame.pc⟩ = some call)
    (hit : fetch p (point s) = some i) (trap : i.action = .trap 4) (w : World)
    (wrong : id ≠ caller.id ∨ origin ≠ call.origin) :
    ¬ Step (dispatch p) (.run s,w) (.stop s (.trap 4 origin (some id)),u) := by
  intro move
  have eq := ((caller_blame saved site hit trap w).2 _).mp move
  cases eq
  exact wrong.elim (fun h => h rfl) (fun h => h rfl)

namespace Contract
variable {c : Scalar.Contract}

theorem refuse_root (link : recover wire c.name budget = some a)
    (bad : WrongRoot m (roots c a.body)) : validate c wire budget m = false := by
  rw [validate,link,Option.any_some,accepts,reject_root bad,Bool.and_false]

theorem at_link (h : Checked m D) (dec : V31.decodeModule wire = some p)
    (sig : layout p c.name = some plan) (ok : validate c wire budget m = true) :
    c.Adequate p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := adequate c h ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem refuse_infinite (h : Checked m D) (dec : V31.decodeModule wire = some p)
    (sig : layout p c.name = some plan) (valid : Represents c.params x)
    (stream : Infinite p.image.code (Scalar.start plan.signature x .contract) seq) :
    validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,fin,_⟩ := ((at_link h dec sig ok).point x valid).total
  exact fin.terminates _ stream

theorem refuse_fault (h : Checked m D)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (valid : Represents c.params x)
    (stop : Reachable p.image.code (Scalar.start plan.signature x .contract) (.stop s e,w))
    (bad : ¬ NormalOrDenied e) : validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ((at_link h dec sig ok).point x valid).total.refuse bad stop

theorem refuse_depth (h : Checked m D) (link : recover wire c.name budget = some a)
    (valid : Represents c.params x) (yes : c.pre.value.eval x = true)
    (bad : ∀ k, a.body.run .contract x k = .fault) : validate c wire budget m = false := by
  apply Bool.eq_false_iff.mpr
  rw [validate,link,Option.any_some]
  intro ok
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,wide⟩,_⟩,_⟩,compact⟩,loops⟩,pins⟩,checked⟩ := ok
  obtain ⟨L,entry,_⟩ := h.roots checked
  obtain ⟨even,odd,mul⟩ := of_decide_eq_true compact
  have e : Support D c.enc := by
    rw [Scalar.Contract.enc,ite_eq_left wide]
    exact ⟨h.body mul,compact_denotes L (h.body even) (h.body odd),by nofun⟩
  let f := a.body.quotePath .contract 219 c.enc c.pre.defined
  obtain ⟨_,proof⟩ := instantiate h L (f.goal_sub c) entry valid
  have input (j) : Denotes D (numeral (x j)) (x j) := .refl _
  obtain ⟨_,normal,_⟩ := (Loops.exactRun h L (Loops.pins_of_checked h loops) proof
    (c.pre.value.denotes L e input) (a.body.denotes L (pins_of_checked h pins) e input)).1 yes
  simp only [Body.guarded,bad,ite_self] at normal
  contradiction

end Contract

namespace Bounded
variable {c : Scalar.Bounded} {v : Nat → Nat}

theorem refuse_root (link : recover wire c.name budget = some a)
    (bad : let j := Graph.start g (g.length-1)
           let r := a.body.frozen.bounded c
           rootAt m j ≠ some r.entry ∨ rootAt m (j+1) ≠ some r.live) :
    validate c wire budget g m = false := by
  apply Bool.eq_false_iff.mpr
  rw [validate,link,Option.any_some]
  intro ok
  obtain ⟨_,_,_,_,entry,live⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  exact bad.elim (fun h => h entry) (fun h => h live)

theorem at_link (h : Checked m D) (spec : c.Interprets dom v)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan)
    (ok : validate c wire budget g m = true) : c.Adequate dom v p plan.signature := by
  obtain ⟨_,_,a,b,good⟩ := adequate c h spec ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem refuse (h : Checked m D) (spec : c.Interprets dom v)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stop : Reachable p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) (.stop s e,w))
    (bad : e ≠ .returned (.word (v n))) : validate c wire budget g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact bad (((at_link h spec dec sig ok).point n yes).2.unique stop)

theorem refuse_infinite (h : Checked m D) (spec : c.Interprets dom v)
    (dec : V31.decodeModule wire = some p) (sig : layout p c.name = some plan) (yes : dom n = true)
    (stream : Infinite p.image.code (Scalar.start plan.signature (Scalar.Bounded.inputs n) .frozen) seq) :
    validate c wire budget g m = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ((at_link h spec dec sig ok).point n yes).2.terminates _ stream

end Bounded
end Oath.BIR.Generic.Recursion
