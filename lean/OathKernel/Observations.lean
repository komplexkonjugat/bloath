import OathKernel.CaseReplay
import OathKernel.WordValue

namespace OathKernel

open Tree
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

inductive Exit where
  | normal (value state : Tree)
  | fail (error state : Tree)
  | trap (state : Tree)
  deriving DecidableEq

def record : Exit → Tree
  | .normal v s => .fork .nil (.fork v s)
  | .fail e s => .fork highBit (.fork e s)
  | .trap s => .fork (.fork highBit .nil) s

theorem record_injective {a b : Exit} (h : record a = record b) : a = b := by
  cases a <;> cases b <;> simp only [record, highBit, Tree.fork.injEq, Exit.normal.injEq,
    Exit.fail.injEq, Exit.trap.injEq, true_and] at * <;>
    first | assumption | cases h.1.1 | cases h.1

def ReturnsNormally : Exit → Prop
  | .normal .. => True
  | _ => False

def Defined : Exit → Prop
  | .trap .. => False
  | _ => True

def Repair (original edited : Exit) :=
  Defined edited ∧ (Defined original → original = edited)

theorem repair_law {a b : Exit} (h : Repair a b) :
    Defined b ∧ (ReturnsNormally a → a = b) ∧ (∀ e s, a = .fail e s → b = .fail e s) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro l
    apply h.2
    cases a <;> first | trivial | contradiction
  · rintro e s rfl
    exact (h.2 True.intro).symm

def original (x y d state : Tree) :=
  x.select (record (.normal (negateBit (negateBit d)) state))
    (y.select (record (.fail d (.fork d state))) (record (.trap state)))

def repaired (x y d state : Tree) :=
  x.select (record (.normal (flag d) state))
    (y.select (record (.fail d (.fork d state))) (record (.fail .nil state)))

theorem checked_repair (x y d s : Tree) :
    ∃ a b, original x y d s = record a ∧ repaired x y d s = record b ∧ Repair a b := by
  have q := repair_claim (fun _ _ => False)
    (plain fun i => if i = 0 then x else if i = 1 then y else if i = 2 then d else s) True.intro
  rcases q with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · exact ⟨.normal (flag d) s, .normal (flag d) s, u, v, True.intro, fun _ => rfl⟩
  · exact ⟨.fail d (.fork d s), .fail d (.fork d s), u, v, True.intro, fun _ => rfl⟩
  · exact ⟨.trap s, .fail .nil s, u, v, True.intro, False.elim⟩

theorem repair_asymmetric (s : Tree) :
    Repair (.trap s) (.fail .nil s) ∧ ¬Repair (.fail .nil s) (.trap s) :=
  ⟨⟨True.intro, False.elim⟩, fun h => h.1⟩

def slowPath (t d s : Tree) :=
  t.select (record (.normal (negateBit (negateBit d)) s)) (.fork highBit s)

def fastPath (d s : Tree) := record (.normal (flag d) s)

theorem checked_guard (t d s : Tree) :
    slowPath t d s = (flag t).select (fastPath d s) (slowPath t d s) :=
  guarded_claim (fun _ _ => False) (plain fun i => if i = 0 then t else if i = 2 then d else s) True.intro

theorem unguarded_wrong : slowPath highBit .nil .nil ≠ fastPath .nil .nil := by decide

def update (h u : Tree) := Tree.fork h.left (.fork u h.right.right)
def storeLeft (a h : Tree) := update h (.fork a h.right.left.right)
def storeRight (b h : Tree) := update h (.fork h.right.left.left b)

theorem checked_frame (pre middle post a b : Tree) :
    let heap := Tree.fork pre (.fork middle post)
    storeLeft a (storeRight b heap) = storeRight b (storeLeft a heap) ∧
    storeRight b (storeLeft a heap) = .fork pre (.fork (.fork a b) post) :=
  frame_claim (fun _ _ => False) (plain fun i => if i = 0 then pre else if i = 1 then middle
    else if i = 2 then post else if i = 3 then a else b) True.intro

theorem overlapping_wrong :
    storeLeft highBit (storeLeft .nil .nil) ≠ storeLeft .nil (storeLeft highBit .nil) := by
  decide

def leadingOnes : Nat → Tree → Tree
  | 0, t => t
  | n+1, t => .fork highBit (leadingOnes n t)

def payload : Nat → Tree → Tree
  | 0, _ => .nil
  | n+1, p => .fork (flag p.left) (payload n p.right)

/- e exponent bits, followed by the quiet bit and p payload bits.
   The sign is separate. A single write followed by two reads is diagonal. -/
def quietWord (e p : Nat) (s d : Tree) :=
  Tree.fork (flag s) (leadingOnes (e+1) (payload p d))
def copyPair (x : Tree) := Tree.fork x x
def PositivePair (e p : Nat) (o : Tree) := ∃ d, o = copyPair (quietWord e p .nil d)
def Wide (e p : Nat) (o : Tree) := ∃ s d, o = copyPair (quietWord e p s d)

theorem quiet32_refines (o : Tree) : PositivePair 8 22 o → Wide 8 22 o :=
  quiet32_claim (fun _ _ => False) (plain fun _ => o)

theorem quiet64_refines (o : Tree) : PositivePair 11 51 o → Wide 11 51 o :=
  quiet64_claim (fun _ _ => False) (plain fun _ => o)

theorem width_ones (n : Nat) (t : Tree) : width (leadingOnes n t) = width t + n := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg Nat.succ h

theorem width_payload (n : Nat) (v : Tree) : width (payload n v) = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n h => exact congrArg Nat.succ (h v.right)

theorem quiet_width (e p : Nat) (s d : Tree) : width (quietWord e p s d) = p + (e+1) + 1 := by
  rw [quietWord, width, width_ones, width_payload]

theorem quiet_strict (e p : Nat) :
    (∃ o, Wide e p o ∧ ¬PositivePair e p o) ∧
    ¬Wide e p (.fork (quietWord e p highBit .nil) (quietWord e p .nil .nil)) := by
  refine ⟨⟨_, ⟨highBit, .nil, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨d, eq⟩
    have bad : highBit = .nil := congrArg (fun t => t.left.left) eq
    contradiction
  · rintro ⟨s, d, eq⟩
    have bad : highBit = .nil := (congrArg (fun t => t.left.left) eq).trans
      (congrArg (fun t => t.right.left) eq).symm
    contradiction

variable {E : Type}

/- For nondeterministic returns a single matching trap must never license
   a change to a simultaneously available defined outcome. Resolve the
   schedule, or require equality of the defined subsets explicitly. -/
def PreservesDefined (s t : List E → Exit → Prop) :=
  (∀ w a, t w a → Defined a) ∧ (∀ w a, s w a → Defined a → t w a) ∧
  (∀ w a, t w a → s w a ∨ ((∃ h, s w (.trap h)) ∧ ∀ v, s w v → ¬Defined v))

theorem deterministic_repair (s t : Exit) (ok : Repair s t) :
    PreservesDefined (E := E) (fun w a => w = [] ∧ a = s) (fun w a => w = [] ∧ a = t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro w a ⟨_, rfl⟩; exact ok.1
  · rintro w a ⟨p, rfl⟩ d; exact ⟨p, ok.2 d⟩
  · rintro w a ⟨p, rfl⟩
    cases s with
    | normal | fail => exact .inl ⟨p, (ok.2 True.intro).symm⟩
    | trap h =>
      refine .inr ⟨⟨h, p, rfl⟩, ?_⟩
      rintro v ⟨_, rfl⟩
      exact id

theorem mixed_trap :
    ∃ s t : List Unit → Exit → Prop,
      (∀ w a, t w a → ∃ b, s w b ∧ Repair b a) ∧ ¬PreservesDefined s t := by
  let a := Exit.normal .nil .nil
  let b := Exit.trap .nil
  let c := Exit.fail .nil .nil
  refine ⟨fun w x => w = [] ∧ (x = a ∨ x = b), fun w x => w = [] ∧ x = c, ?_, ?_⟩
  · rintro w x ⟨h, rfl⟩
    exact ⟨b, ⟨h, .inr rfl⟩, True.intro, False.elim⟩
  · intro h
    have bad : a = c := (h.2.1 [] a ⟨rfl, .inl rfl⟩ True.intro).2
    contradiction

end OathKernel
