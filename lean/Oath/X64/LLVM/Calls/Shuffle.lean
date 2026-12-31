import Oath.X64.LLVM.Calls.Spills

namespace Oath.X64.LLVM.Calls
open Arch
open Oath.X64.LLVM.Target (Image)
set_option backward.match.sparseCases false
variable {b : World} {j : Option Continuation} {q : Bank} {m : Machine} {a : Address}

theorem savedSmall (v : Valid b j q m) (ok : savedWord q.file a w = some x) :
    x.eval b.arg < 2^w := by
  obtain ⟨_,_,_,_,eq,_⟩ := savedRead v ok
  rw [← eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

def insert (e : Image) (q : Bank) (d a : Nat) (src : Address) (k : Nat) :
    Option (Transition e q (fun m => Extra.exec m (.insert d a src k))) := do
  if h : d < 16 ∧ a < 16 ∧ k < 4 then
    let dest : GP := ⟨d,h.1⟩
    let reg : GP := ⟨a,h.2.1⟩
    let u ← (q.view reg 32 k).attach
    let x ← (savedWord q.file src 32).attach
    let xs := fun i => if i = k then x.val else u.val.get i
    return exactOp e q _ (q.put dest 32 (k+1) xs) rfl (by
      intro b j m _ _ v
      let raw := (m.vec reg).bits%2^128
      let lanes := fun i => Lane.mk (if i = k then x.val.eval b.arg else laneBits 32 raw i) 0
      let z := Lane.pack 32 lanes 4
      refine ⟨m.put dest true 128 z.value,?_,?_⟩
      · simp only [Extra.exec,show m.read (.vec a 128) = .ok raw from read_vec m reg _,
          narrowRead v x.property,State.index,dite_eq_left h.1,bind,pure,Except.bind,Except.pure]; rfl
      apply v.put _ _ _ _ (by decide) (Nat.zero_lt_succ _)
      intro i hi
      have fit := Nat.le_trans hi h.2.2
      have size : (i+1)*32 ≤ 128 := Nat.mul_le_mul_right 32 fit
      rw [wrote _ _ _ (.inl rfl) size,packed _ _ fit]
      simp only [lanes,xs,raw]
      split
      · exact Nat.mod_eq_of_lt (savedSmall v x.property)
      · next ne =>
        rw [lane_mod _ size,laneBits,Nat.mod_mod]
        exact v.view u.property (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) ne))
  else none

def duplicate (e : Image) (q : Bank) (d n : Nat) (a : Address) :
    Option (Transition e q (fun m => Extra.exec m (.duplicate d n a))) := do
  if h : d < 16 ∧ (n = 128 ∨ n = 256) ∧ 0 < n/64 then
    let dest : GP := ⟨d,h.1⟩
    let x ← (savedWord q.file a 64).attach
    return exactOp e q _ (q.put dest 64 (n/64) (fun _ => x.val)) rfl (by
      intro b j m _ _ v
      let z := Lane.pack 64 (fun _ => ⟨x.val.eval b.arg,0⟩) (n/64)
      refine ⟨m.put dest true n z.value,?_,?_⟩
      · simp only [Extra.exec,narrowRead v x.property,State.index,dite_eq_left h.1,bind,pure,
          Except.bind,Except.pure]; rfl
      apply v.put _ _ _ _ (by decide) h.2.2
      intro i hi
      rw [wrote _ _ _ h.2.1 (Nat.le_trans (Nat.mul_le_mul_right 64 hi) (Nat.div_mul_le_self ..)),
        packed _ _ hi]
      exact Nat.mod_eq_of_lt (savedSmall v x.property))
  else none

def broadcast (e : Image) (q : Bank) (d n : Nat) (a : Address) :
    Option (Transition e q (basic true .broadcastss [.vec d n,.mem a 32])) := do
  if h : d < 16 ∧ (n = 128 ∨ n = 256) ∧ 0 < n/32 then
    let dest : GP := ⟨d,h.1⟩
    let x ← (savedWord q.file a 32).attach
    return exactOp e q _ (q.put dest 32 (n/32) (fun _ => x.val)) rfl (by
      intro b j m _ _ v
      let z := Lane.pack 32 (fun _ => ⟨Lane.copy 32 (x.val.eval b.arg),0⟩) (n/32)
      refine ⟨(m.raise z.status).put dest true n z.value,?_,?_⟩
      · change (do
          let p ← m.read (.mem a 32)
          let r := Lane.pack 32 (fun _ => ⟨Lane.copy 32 p,0⟩) (n/32)
          return Plan.exact (← (m.raise r.status).write true (.vec d n) r.value)) = _
        delta Machine.write
        simp only [narrowRead v x.property,State.index,dite_eq_left h.1,bind,pure,
          Except.bind,Except.pure]; rfl
      apply (v.raise _).put _ _ _ _ (by decide) h.2.2
      intro i hi
      rw [wrote _ _ _ h.2.1 (Nat.le_trans (Nat.mul_le_mul_right 32 hi) (Nat.div_mul_le_self ..)),
        packed _ _ hi]
      simp only [Lane.copy,Nat.mod_eq_of_lt (savedSmall v x.property)])
  else none

def odd (e : Image) (q : Bank) (d a : Nat) :
    Option (Transition e q (fun m => Extra.exec m (.odd d a))) := do
  if h : d < 16 ∧ a < 16 then
    let dest : GP := ⟨d,h.1⟩
    let src : GP := ⟨a,h.2⟩
    let u ← (q.view src 32 4).attach
    return exactOp e q _ (q.put dest 32 1 (fun _ => u.val.get 1)) rfl (by
      intro b j m _ _ v
      let y := (m.vec src).bits%2^128
      let z := Lane.pack 32 (fun i => ⟨laneBits 32 y (i/2*2+1),0⟩) 4
      refine ⟨m.put dest true 128 z.value,?_,?_⟩
      · simp only [Extra.exec,show m.read (.vec a 128) = .ok y from read_vec m src _,
          State.index,dite_eq_left h.1,bind,pure,Except.bind,Except.pure]; rfl
      apply v.put _ _ _ _ (by decide) Nat.zero_lt_one
      intro i hi
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),wrote _ _ _ (.inl rfl) (by decide),
        packed _ _ (by decide)]
      change laneBits 32 y 1%2^32 = _
      rw [laneBits,Nat.mod_mod]
      exact vec_get (n := 128) v u.property (by decide : 1 < 128/32))
  else none

def shuffle (e : Image) (q : Bank) (d a w : Nat) :
    Option (Transition e q (fun m => Extra.exec m (.shuffle d a))) := do
  if h : d < 16 ∧ a < 16 ∧ (w = 32 ∨ w = 64) ∧ w ≤ 64 ∧ 64/w < 128/w then
    let dest : GP := ⟨d,h.1⟩
    let src : GP := ⟨a,h.2.1⟩
    let u ← (q.view src w (128/w)).attach
    return exactOp e q _ (q.put dest w 1 (fun _ => u.val.get (64/w))) rfl (by
      intro b j m _ _ v
      let y := (m.vec src).bits%2^128
      let z := Lane.pack 64 (fun i => ⟨laneBits 64 y (1-i),0⟩) 2
      refine ⟨m.put dest true 128 z.value,?_,?_⟩
      · simp only [Extra.exec,show m.read (.vec a 128) = .ok y from read_vec m src _,
          State.index,dite_eq_left h.1,bind,pure,Except.bind,Except.pure]; rfl
      have le := h.2.2.2.1
      apply v.put _ _ _ _ (Nat.le_trans le (by decide)) Nat.zero_lt_one
      intro i hi
      have read := vec_get (n := 128) v u.property h.2.2.2.2
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),lowLane _ (Nat.le_trans le (by decide))]
      change z.value%2^128%2^w = _
      have low : z.value%2^64 = laneBits 64 y 1%2^64 := by
        have eq := packed 64 (fun i => Lane.mk (laneBits 64 y (1-i)) 0) (by decide : 0 < 2)
        rw [laneBits,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at eq
        exact eq
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_trans le (by decide : 64 ≤ 128))),
        ← Nat.mod_mod_of_dvd z.value (Nat.pow_dvd_pow _ le),low,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le),laneBits,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]
      rcases h.2.2.1 with rfl|rfl <;> exact read)
  else none

def lastLane (e : Image) (q : Bank) (d a k : Nat) :
    Option (Transition e q (basic true .shufps [.vec d 128,.vec a 128,.vec a 128,.imm 255 k])) := do
  if h : d < 16 ∧ a < 16 then
    let dest : GP := ⟨d,h.1⟩
    let src : GP := ⟨a,h.2⟩
    let u ← (q.view src 32 4).attach
    return exactOp e q _ (q.put dest 32 1 (fun _ => u.val.get 3)) rfl (by
      intro b j m _ _ v
      let y := (m.vec src).bits%2^128
      let z := Lane.pack 32 (Lane.shuffle y y 255) 4
      refine ⟨(m.raise z.status).put dest true 128 z.value,?_,?_⟩
      · conv => lhs; whnf
        delta Machine.write
        simp only [ite_true,Bool.not_true,show m.read (.vec a 128) = .ok y from read_vec m src _,
          State.index,dite_eq_left h.1,bind,pure,Except.bind,Except.pure,Operand.width,
          show 128 / 32 = 4 from rfl,z,dest]
      apply (v.raise _).put _ _ _ _ (by decide) Nat.zero_lt_one
      intro i hi
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),wrote _ _ _ (.inl rfl) (by decide),
        packed _ _ (by decide)]
      change laneBits 32 y 3%2^32 = _
      rw [laneBits,Nat.mod_mod]
      exact vec_get (n := 128) v u.property (by decide : 3 < 128/32))
  else none

def extract (e : Image) (q : Bank) (d a w k : Nat) :
    Option (Transition e q (basic true .extractf128 [.vec d 128,.vec a 256,.imm 1 k])) := do
  if h : d < 16 ∧ a < 16 ∧ w ≤ 128 ∧ 0 < 128/w ∧ w*(128/w) = 128 ∧ 128/w+128/w = 256/w then
    let dest : GP := ⟨d,h.1⟩
    let src : GP := ⟨a,h.2.1⟩
    let u ← (q.view src w (256/w)).attach
    return exactOp e q _ (q.put dest w (128/w) (fun i => u.val.get (128/w+i))) rfl (by
      intro b j m _ _ v
      let y := (m.vec src).bits%2^256
      refine ⟨m.put dest true 128 (laneBits 128 y 1),?_,?_⟩
      · change (do
          let x ← m.read (.vec a 256)
          return Plan.exact (← m.write true (.vec d 128) (laneBits 128 x 1))) = _
        delta Machine.write
        simp only [show m.read (.vec a 256) = .ok y from read_vec m src _,
          State.index,dite_eq_left h.1,bind,pure,Except.bind,Except.pure]; rfl
      obtain ⟨_,_,le,pos,eq,sz⟩ := h
      apply v.put _ _ _ _ le pos
      intro i hi
      have fit := Nat.le_trans (Nat.mul_le_mul_right w hi) (Nat.div_mul_le_self ..)
      have lt : 128/w+i < 256/w := sz ▸ Nat.add_lt_add_left hi _
      rw [wrote _ _ _ (.inl rfl) fit,show laneBits 128 y 1 = y/2^128%2^128 from rfl,
        lane_mod _ fit,laneBits,Nat.div_div_eq_div_mul,← Nat.pow_add]
      have read := vec_get (n := 256) v u.property lt
      rw [laneBits,Nat.mul_add,eq] at read
      exact read)
  else none

end Oath.X64.LLVM.Calls
