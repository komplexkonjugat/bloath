import Oath.Wasm.Linear.Layout

namespace Oath.Wasm.Structural.Linear
set_option backward.match.sparseCases false

-- A write can change only its half-open interval. A copy reads the old
-- interval even when the addresses coincide.
structure Patch (m u : Memory) (a n : Nat) : Prop where
  pages : u.pages = m.pages
  limit : u.limit = m.limit
  outside : ∀ i, i < a ∨ a+n ≤ i → u.read i = m.read i

structure Copy (m u : Memory) (a b n : Nat) : Prop extends Patch m u a n where
  inside : ∀ i, i < n → u.read (a+i) = m.read (b+i)

def Cells (m : Memory) (a : Nat) (k : Lane) (n : Nat) (f : Nat → Nat) :=
  ∀ i, i < n → m.load (a+k.bytes*i) k.bytes = some (f i) ∧ f i < 2^k.bits

variable {m u v : Memory} {a b n p q z i j : Nat} {k : Lane} {f : Nat → Nat}

theorem Patch.refl (m : Memory) (a n : Nat) : Patch m m a n :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Patch.extend (h : Patch m u a n) (lo : b ≤ a) (hi : a+n ≤ b+p) : Patch m u b p :=
  ⟨h.pages,h.limit,fun _ miss => h.outside _
    (miss.imp (fun lt => Nat.lt_of_lt_of_le lt lo) (Nat.le_trans hi))⟩

theorem Patch.trans (h : Patch m u a n) (g : Patch u v a n) : Patch m v a n :=
  ⟨g.pages.trans h.pages,g.limit.trans h.limit,fun _ miss =>
    (g.outside _ miss).trans (h.outside _ miss)⟩

theorem replaced {src : Fin n → Octet} (h : m.replace a n src = some u) : Patch m u a n := by
  obtain ⟨_,pages,lim⟩ := Memory.replace_bound h
  exact ⟨pages,lim,fun _ miss => Memory.replace_outside h (fun hit =>
    miss.elim (Nat.not_lt_of_le hit.1) (fun ge => Nat.not_lt_of_le ge hit.2))⟩

private theorem little_endian (n z : Nat) (small : z < 256^n) :
    little (List.ofFn fun i : Fin n => (Memory.octet (z/256^i.val)).val) = z := by
  induction n generalizing z with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)).symm
  | succ n ih =>
    rw [List.ofFn,Fin.foldr_succ]
    have h : z/256 < 256^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [← Nat.pow_succ]; exact small)
    have eq (i : Fin n) : z/256^i.succ.val = (z/256)/256^i.val := by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm 256,Fin.val_succ,Nat.pow_succ]
    simp only [eq]
    change (z/1)%256 + 256*little _ = _
    unfold List.ofFn at ih
    rw [Nat.div_one,ih _ h,Nat.mod_add_div]

theorem loaded (ok : a+n ≤ m.size)
    (data : ∀ i : Fin n, m.read (a+i.val) = some (Memory.octet (z/256^i.val)))
    (small : z < 256^n) : m.load a n = some z := by
  have eq : (fun i : Fin n => (m.cells (Memory.within ok i)).val) =
      fun i : Fin n => (Memory.octet (z/256^i.val)).val := by
    funext i
    have h := data i
    rw [Memory.read,dite_eq_left (show a+i.val < m.size from (Memory.within ok i).isLt)] at h
    exact congrArg Fin.val (Option.some.inj h)
  rw [Memory.load,dite_eq_left ok,eq,little_endian _ _ small]

theorem stored (ok : m.store a n z = some u) (small : z < 256^n) :
    u.load a n = some z := by
  obtain ⟨bound,pages,_⟩ := Memory.replace_bound ok
  exact loaded (by unfold Memory.size; rw [pages]; exact bound) (Memory.store_byte ok) small

theorem load_eq (h : m.load a n = some z) (ok : b+n ≤ u.size)
    (same : ∀ i, i < n → u.read (b+i) = m.read (a+i)) : u.load b n = some z := by
  have src := Memory.load_bound h
  have eq : (fun i : Fin n => (u.cells (Memory.within ok i)).val) =
      fun i : Fin n => (m.cells (Memory.within src i)).val := by
    funext i
    have hit := same i.val i.isLt
    rw [Memory.read,Memory.read,
      dite_eq_left (show b+i.val < u.size from (Memory.within ok i).isLt),
      dite_eq_left (show a+i.val < m.size from (Memory.within src i).isLt)] at hit
    exact congrArg Fin.val (Option.some.inj hit)
  rw [Memory.load,dite_eq_left src] at h
  rw [Memory.load,dite_eq_left ok,eq]; exact h

theorem Patch.load (h : Patch m u a n) (old : m.load b p = some z)
    (miss : b+p ≤ a ∨ a+n ≤ b) : u.load b p = some z := by
  apply load_eq old
  · unfold Memory.size; rw [h.pages]; exact Memory.load_bound old
  · intro j lt
    exact h.outside _ (miss.imp (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt b))
      (fun lo => Nat.le_trans lo (Nat.le_add_right ..)))

theorem copied (h : m.copy a b n = some u) : Copy m u a b n := by
  unfold Memory.copy at h
  split at h
  · next bound =>
    refine ⟨replaced h,?_⟩
    intro i lt
    have hi : b+i < m.size := (Memory.within bound ⟨i,lt⟩).isLt
    conv => rhs; rw [Memory.read,dite_eq_left hi]
    exact Memory.replace_inside h ⟨i,lt⟩
  · contradiction

theorem Copy.load (h : Copy m u a b n) (endAt : a+n ≤ m.size)
    (sub : i+p ≤ n) (old : m.load (b+i) p = some z) : u.load (a+i) p = some z := by
  apply load_eq old
  · unfold Memory.size; rw [h.pages,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left sub _) endAt
  · intro j lt
    rw [Nat.add_assoc,Nat.add_assoc]
    exact h.inside _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) sub)

theorem cell_end (k : Lane) (lt : i < n) : k.bytes*i+k.bytes ≤ k.bytes*n := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt

theorem Cells.keep (live : Cells m a k n f) (h : Patch m u b p)
    (miss : a+k.bytes*n ≤ b ∨ b+p ≤ a) : Cells u a k n f := by
  intro i lt
  refine ⟨h.load (live i lt).1 (miss.imp ?_ fun lo => Nat.le_trans lo (Nat.le_add_right ..)),
    (live i lt).2⟩
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (cell_end _ lt) _)

theorem Cells.move (live : Cells m b k n f) (h : Copy m u a b p)
    (good : a+p ≤ m.size) (le : k.bytes*n ≤ p) : Cells u a k n f :=
  fun i lt => ⟨h.load good (Nat.le_trans (cell_end k lt) le) (live i lt).1,(live i lt).2⟩

theorem Cells.set (live : Cells m a k n f) (small : z < 2^k.bits)
    (ok : m.store (a+k.bytes*i) k.bytes z = some u) :
    Cells u a k n (BIR.storeByte f i z) := by
  intro j hj
  unfold BIR.storeByte
  split
  · next eq =>
    subst j
    exact ⟨stored ok (by rw [Lane.bits,Nat.pow_mul] at small; exact small),small⟩
  · next ne =>
    refine ⟨(replaced ok).load (live j hj).1 ?_,(live j hj).2⟩
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · left; rw [Nat.add_assoc]; exact Nat.add_le_add_left (cell_end _ lt) _
    · right; rw [Nat.add_assoc]; exact Nat.add_le_add_left (cell_end _ lt) _

theorem can_store (h : a+n ≤ m.size) (z : Nat) : ∃ u, m.store a n z = some u := by
  unfold Memory.store Memory.replace; rw [ite_eq_left h]; exact ⟨_,rfl⟩

theorem can_copy (ha : a+n ≤ m.size) (hb : b+n ≤ m.size) : ∃ u, m.copy a b n = some u := by
  unfold Memory.copy; rw [dite_eq_left hb,Memory.replace,ite_eq_left ha]; exact ⟨_,rfl⟩

end Oath.Wasm.Structural.Linear
