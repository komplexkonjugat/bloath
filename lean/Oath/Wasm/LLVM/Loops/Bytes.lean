import Oath.Wasm.LLVM.Loops.Invariant

/- The reservation can include alignment padding. Only bytes in the
   fill and the individual narrow stores may change. The four words on
   a rejected precondition and the retirement flag are proved separately,
   before any fill. -/
namespace Oath.Wasm.LLVM.Loops
open Structural.Linear (Patch Cells replaced stored loaded can_store)
open BIR.Generic (calculate bits bits_range)
set_option backward.match.sparseCases false

theorem filled {m u : Memory} {base n byte : Nat} (small : byte < 256)
    (fill : m.fill base byte n = some u) :
    Patch m u base n ∧ Cells u base .byte n (fun _ => byte) := by
  have patch := replaced fill
  have bound : base+n ≤ u.size := by
    unfold Memory.size; rw [patch.pages]; exact (Memory.replace_bound fill).1
  refine ⟨patch,fun i lt => ⟨?_,small⟩⟩
  change u.load (base+1*i) 1 = some byte
  rw [Nat.one_mul]
  refine loaded (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left lt base) bound) ?_ small
  intro j
  have eq : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [eq,Nat.add_zero,Nat.pow_zero,Nat.div_one]
  exact Memory.replace_inside fill ⟨i,lt⟩

theorem truncate_store (m : Memory) (base x : Nat) :
    m.store base 1 x = m.store base 1 (x%256) := by
  unfold Memory.store
  congr 1
  funext i
  simp [Memory.octet]

theorem update {m u : Memory} {base n i x : Nat} {f : Nat → Nat}
    (live : Cells m base .byte n f) (lt : i < n) (small : x < 256)
    (put : m.store (base+i) 1 x = some u) :
    Patch m u base n ∧ Cells u base .byte n (BIR.storeByte f i x) := by
  refine ⟨(replaced put).extend (Nat.le_add_right ..)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left lt base),live.set (i := i) small ?_⟩
  change m.store (base+1*i) 1 x = some u
  rw [Nat.one_mul]; exact put

theorem index_bound {i k b : Nat} : i / 2^k < b ↔ i < 2^k*b := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm]

theorem quotient {i k : Nat} (raw : i < 2^32) :
    i/2^k < 2^32 ∧ calculate ⟨64,false⟩ .div i (2^k) = .ok (i/2^k) ∧
      calculate ⟨64,false⟩ .rem i (2^k) = .ok (i%2^k) := by
  have small : i/2^k < 2^32 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
    (Nat.lt_of_lt_of_le raw (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)))
  obtain ⟨d,r⟩ := BIR.Generic.divrem_exact (a := i) (t := ⟨64,false⟩)
    (Nat.ne_of_gt (Nat.two_pow_pos k)) (by rintro ⟨bad,_⟩; contradiction)
  have hd : i/2^k < 2^64 := Nat.lt_trans small (by decide)
  have hr : i%2^k < 2^64 := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mod_le ..) raw) (by decide)
  refine ⟨small,?_,?_⟩
  · rw [d,show BIR.Generic.Integer.value ⟨64,false⟩ i = ↑i from rfl,
      show BIR.Generic.Integer.value ⟨64,false⟩ (2^k) = ↑(2^k : Nat) from rfl,
      ← Int.ofNat_tdiv,BIR.Generic.Integer.encode_nat,BIR.Generic.Integer.modulus,Nat.mod_eq_of_lt hd]
  · rw [r,show BIR.Generic.Integer.value ⟨64,false⟩ i = ↑i from rfl,
      show BIR.Generic.Integer.value ⟨64,false⟩ (2^k) = ↑(2^k : Nat) from rfl,
      ← Int.ofNat_tmod,BIR.Generic.Integer.encode_nat,BIR.Generic.Integer.modulus,Nat.mod_eq_of_lt hr]

theorem narrow_or {x y : Nat} (hx : x < 256) (hy : y < 256) :
    bits (· || ·) 32 x y = bits (· || ·) 8 x y := by
  apply bits_ext _ _ _ _ (Nat.lt_trans (bits_range ..) (by decide))
  intro i _
  rw [BIR.Generic.bits_digit]
  by_cases low : i < 8
  · rw [decide_eq_true low,Bool.true_and]
  · rw [decide_eq_false low,Bool.false_and,high_clear (w := 8) hx (Nat.le_of_not_lt low),
      high_clear (w := 8) hy (Nat.le_of_not_lt low)]; rfl

theorem column {k i : Nat} (w : k ≤ 3) :
    i%2^k < 8 ∧ 2^(i%2^k) < 256 ∧
    bits (· && ·) 32 i (2^k-1) = i%2^k ∧
    calculate ⟨8,false⟩ .shl 1 (i%2^k) = .ok (2^(i%2^k)) := by
  have lt : i%2^k < 8 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
    (Nat.pow_le_pow_right (by decide : 0 < 2) w)
  have raw : 2^(i%2^k) < 256 := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ lt)) (by decide)
  refine ⟨lt,raw,mask _ _ _ (Nat.le_trans w (by decide)),?_⟩
  rw [(BIR.Generic.shift_exact (t := ⟨8,false⟩) lt 1).1,Nat.one_mul]
  exact congrArg Except.ok (Nat.mod_eq_of_lt raw)

def recordLaws (spec : Spec) (o : BIR.Origin) : Laws :=
  let b := spec.base
  [.store 0 4 (.num b) (.num 5) 1,
   .store 1 4 (.num (b+4)) (.num (o.getD 0xffffffff)) 2,
   .store 2 4 (.num (b+8)) (.num spec.physical) 3,
   .store 3 4 (.num (b+12)) (.num 0) 4]

theorem recordSteps {p : Image} {mem : Memory} {spec : Spec} {o : BIR.Origin}
    (fits : Fits p mem) (size : spec.base+16 ≤ mem.size)
    (org : o.getD 0xffffffff < 2^32) (id : spec.physical < 2^32) :
    ∃ ms : Nat → Memory, ms 0 = mem ∧ (∀ j, Fits p (ms j)) ∧
      (∀ r : Model, r.mem = ms → Valid (recordLaws spec o) r) ∧
      Patch mem (ms 4) spec.base 16 ∧ (ms 4).record spec.base = some (spec.record 4 o).words := by
  let b := spec.base
  have within (n : Nat) (le : n ≤ 16) : b+n ≤ mem.size :=
    Nat.le_trans (Nat.add_le_add_left le _) size
  obtain ⟨a,sa⟩ := can_store (within 4 (by decide)) 5
  have pa := replaced sa
  obtain ⟨c,sc⟩ := can_store (m := a) (a := b+4) (n := 4)
    (by unfold Memory.size; rw [pa.pages]; exact within 8 (by decide)) (o.getD 0xffffffff)
  have pc := replaced sc
  obtain ⟨d,sd⟩ := can_store (m := c) (a := b+8) (n := 4)
    (by unfold Memory.size; rw [pc.pages,pa.pages]; exact within 12 (by decide)) spec.physical
  have pd := replaced sd
  obtain ⟨e,se⟩ := can_store (m := d) (a := b+12) (n := 4)
    (by unfold Memory.size; rw [pd.pages,pc.pages,pa.pages]; exact size) 0
  have pe := replaced se
  let ms : Nat → Memory := fun | 0 => mem | 1 => a | 2 => c | 3 => d | _ => e
  refine ⟨ms,rfl,?_,?_,?_,?_⟩
  · have step {u v : Memory} {i n : Nat} (ok : Fits p u) (h : Patch u v i n) : Fits p v :=
      ⟨h.pages.trans ok.1,h.limit.trans ok.2⟩
    intro j
    unfold ms
    split
    · exact fits
    · exact step fits pa
    · exact step (step fits pa) pc
    · exact step (step (step fits pa) pc) pd
    · exact step (step (step (step fits pa) pc) pd) pe
  · intro r hr
    simp only [recordLaws,cons,Law.holds,hr,E.eval]
    exact ⟨sa,sc,sd,se,empty _⟩
  · have sub (n : Nat) (le : n ≤ 16) := Nat.add_le_add_left le b
    exact (((pa.extend (Nat.le_refl _) (sub 4 (by decide))).trans
      (pc.extend (Nat.le_add_right ..) (sub 8 (by decide)))).trans
      (pd.extend (Nat.le_add_right ..) (sub 12 (by decide)))).trans
      (pe.extend (Nat.le_add_right ..) (Nat.le_refl _))
  · have dis {n m : Nat} (le : n ≤ m) : b+n ≤ b+m := Nat.add_le_add_left le b
    have a1 := pe.load (pd.load (pc.load (stored sa (by decide)) (.inl (Nat.le_refl _)))
      (.inl (dis (by decide)))) (.inl (dis (by decide)))
    have a2 := pe.load (pd.load (stored sc org) (.inl (Nat.le_refl _)))
      (.inl (dis (n := 8) (by decide)))
    have a3 := pe.load (stored sd id) (.inl (Nat.le_refl _))
    have a4 := stored se (by decide)
    change e.record b = _
    rw [Memory.record,a1,a2,a3,a4]; rfl

def retireLaws (spec : Spec) (o : BIR.Origin) : Laws :=
  recordLaws spec o ++ [.store 4 4 (.num (spec.base+16)) (.num 2) 5]

theorem retireSteps {p : Image} {mem : Memory} {spec : Spec} {o : BIR.Origin}
    (fits : Fits p mem) (size : spec.base+20 ≤ mem.size)
    (org : o.getD 0xffffffff < 2^32) (id : spec.physical < 2^32) :
    ∃ ms : Nat → Memory, ms 0 = mem ∧ (∀ j, Fits p (ms j)) ∧
      (∀ r : Model, r.mem = ms → Valid (retireLaws spec o) r) ∧
      Patch mem (ms 5) spec.base 20 ∧ (ms 5).record spec.base = some (spec.record 4 o).words ∧
      (ms 5).load (spec.base+16) 4 = some 2 := by
  have room := Nat.add_le_add_left (show 16 ≤ 20 by decide) spec.base
  obtain ⟨ms,initial,live,laws,patch,words⟩ := recordSteps (spec := spec) (o := o)
    fits (Nat.le_trans room size) org id
  obtain ⟨u,put⟩ := can_store (m := ms 4) (a := spec.base+16) (n := 4)
    (by unfold Memory.size; rw [patch.pages]; exact size) 2
  have last := replaced put
  let next := fun j => if j = 5 then u else ms j
  refine ⟨next,initial,?_,?_,(patch.extend (Nat.le_refl _) room).trans
    (last.extend (Nat.le_add_right ..) (Nat.le_refl _)),?_,stored put (by decide)⟩
  · intro j
    unfold next
    split
    · exact ⟨last.pages.trans (live 4).1,last.limit.trans (live 4).2⟩
    · exact live j
  · intro r hr
    have first := laws {r with mem := ms} rfl
    simp only [retireLaws,append,recordLaws,cons,Law.holds,hr,E.eval] at first ⊢
    exact ⟨⟨first.1,first.2.1,first.2.2.1,first.2.2.2.1,empty _⟩,put,empty _⟩
  · obtain ⟨_,a,w⟩ := Option.bind_eq_some_iff.mp words
    obtain ⟨_,b,w⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨_,c,w⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨_,d,w⟩ := Option.bind_eq_some_iff.mp w
    change u.record spec.base = _
    have dis (n : Nat) (le : n ≤ 16) := Nat.add_le_add_left le spec.base
    rw [Memory.record,last.load a (.inl (dis 4 (by decide))),last.load b (.inl (dis 8 (by decide))),
      last.load c (.inl (dis 12 (by decide))),last.load d (.inl (Nat.le_refl _))]
    exact w

end Oath.Wasm.LLVM.Loops
