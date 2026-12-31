import Init

/- A cost semantics for a closed fragment of call-by-name conversion.
   The last two indices count ticks and emitted nodes. Constructors group
   the fixed work of stepping one elimination spine, beta reduction and
   substitution in the three fixed bodies. No space is reclaimed within
   a single call to weak. The implementation comparison is experimental. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1200000

inductive NatCall where
  | zero
  | succ (x : NatCall)
  | alias (x : NatCall)
  | plus (x y : NatCall)
  | addRec (x y : NatCall)
  | power (x : NatCall)
  | drain (x : NatCall)
  | drainRec (x : NatCall)

def literalCall : Nat → NatCall
  | 0 => .zero
  | n+1 => .succ (literalCall n)

inductive Weak : NatCall → Option NatCall → Nat → Nat → Prop where
  | zero : Weak .zero none 1 0
  | succ {x} : Weak (.succ x) (some x) 2 0
  | alias {x h t a} : Weak x h t a → Weak (.alias x) h (t+1) a
  | plus {x y h t a} : Weak (.addRec x y) h t a → Weak (.plus x y) h (t+22) (a+3)
  | addZ {x y h t a u b} : Weak x none t a → Weak y h u b →
      Weak (.addRec x y) h (t+u+5) (a+b)
  | addS {x y p t a} : Weak x (some p) t a →
      Weak (.addRec x y) (some (.addRec p y)) (t+14) (a+8)
  | powerZ {x t a} : Weak x none t a → Weak (.power x) (some .zero) (t+7) a
  | powerS {x p h t a u b} : Weak x (some p) t a →
      Weak (.plus (.power p) (.power p)) h u b → Weak (.power x) h (t+u+14) (a+b+9)
  | drain {x t a} : Weak (.drainRec x) none t a → Weak (.drain x) none (t+18) (a+1)
  | drainZ {x t a} : Weak x none t a → Weak (.drainRec x) none (t+6) a
  | drainS {x p t a u b} : Weak x (some p) t a → Weak (.drainRec p) none u b →
      Weak (.drainRec x) none (t+u+10) (a+b+7)

inductive Spine : NatCall → Nat → Nat → Nat → Prop where
  | zero {x t a} : Weak x none t a → Spine x 0 t a
  | succ {x y n t a u b} : Weak x (some y) t a → Spine y n u b →
      Spine x (n+1) (t+u) (a+b)

variable {x y : NatCall} {h h' : Option NatCall} {t a u b n m : Nat}

theorem Weak.unique (p : Weak x h t a) (q : Weak x h' u b) : h = h' ∧ t = u ∧ a = b := by
  induction p generalizing h' u b with
  | zero | succ => cases q; exact ⟨rfl,rfl,rfl⟩
  | alias _ ih | plus _ ih | drain _ ih =>
    cases q
    rename_i r
    obtain ⟨e,g,z⟩ := ih r
    rw [e,g,z]
    exact ⟨rfl,rfl,rfl⟩
  | addZ _ _ ih jt =>
    cases q with
    | addZ r s =>
      obtain ⟨_,rfl,rfl⟩ := ih r
      obtain ⟨rfl,rfl,rfl⟩ := jt s
      exact ⟨rfl,rfl,rfl⟩
    | addS r => have e := (ih r).1; contradiction
  | addS _ ih =>
    cases q with
    | addZ r => have e := (ih r).1; contradiction
    | addS r =>
      obtain ⟨e,rfl,rfl⟩ := ih r
      cases e
      exact ⟨rfl,rfl,rfl⟩
  | powerZ _ ih =>
    cases q with
    | powerZ r =>
      obtain ⟨_,rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl,rfl⟩
    | powerS r => have e := (ih r).1; contradiction
  | powerS _ _ ih jt =>
    cases q with
    | powerZ r => have e := (ih r).1; contradiction
    | powerS r s =>
      obtain ⟨e,rfl,rfl⟩ := ih r
      cases e
      obtain ⟨rfl,rfl,rfl⟩ := jt s
      exact ⟨rfl,rfl,rfl⟩
  | drainZ _ ih =>
    cases q with
    | drainZ r =>
      obtain ⟨_,rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl,rfl⟩
    | drainS r => have e := (ih r).1; contradiction
  | drainS _ _ ih jt =>
    cases q with
    | drainZ r => have e := (ih r).1; contradiction
    | drainS r s =>
      obtain ⟨e,rfl,rfl⟩ := ih r
      cases e
      obtain ⟨_,rfl,rfl⟩ := jt s
      exact ⟨rfl,rfl,rfl⟩

theorem Spine.before (p : Spine x n t a)
    (f : ∀ {h t a}, Weak x h t a → Weak y h (t+u) (a+b)) :
    Spine y n (t+u) (a+b) := by
  cases p with
  | zero e => exact .zero (f e)
  | succ e r =>
    rw [Nat.add_right_comm _ _ u,Nat.add_right_comm _ _ b]
    exact .succ (f e) r

theorem Spine.addition (p : Spine x n t a) (q : Spine y m u b) :
    Spine (.addRec x y) (n+m) (t+u+n*14+5) (a+b+n*8) := by
  induction p with
  | @zero x t a e =>
    simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero]
    rw [Nat.add_comm t u,Nat.add_assoc,Nat.add_comm a b]
    apply q.before
    intro h l k w
    rw [← Nat.add_assoc,Nat.add_comm l t,Nat.add_comm k a]
    exact .addZ e w
  | @succ x v n t a z e l _ ih =>
    rw [Nat.succ_add,Nat.succ_mul,Nat.succ_mul]
    have r := Spine.succ (Weak.addS (y := y) l) ih
    simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] at r ⊢
    exact r

theorem Spine.plus (p : Spine x n t a) (q : Spine y m u b) :
    Spine (.plus x y) (n+m) (t+u+n*14+5+22) (a+b+n*8+3) :=
  (p.addition q).before (fun h => .plus h)

theorem Spine.draining (p : Spine x n t a) :
    Weak (.drainRec x) none (t+n*10+6) (a+n*7) := by
  induction p with
  | zero h => exact .drainZ h
  | @succ x y n t a u b h _ ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have r := Weak.drainS h ih
    simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] at r ⊢
    exact r

theorem Spine.index (p : Spine x n t a) :
    Weak (.drain (.alias x)) none (t+1+n*10+6+18) (a+n*7+1) := by
  have w : Spine (.alias x) n (t+1) (a+0) := p.before (fun h => .alias h)
  exact .drain w.draining

end OathKernel
