import Oath.X64.LLVM.Calls.Produce

/- LLVM spills all 16 bytes even for a scalar argument. Only the original
   low word can be used as data. Both stores and both reloads must succeed. -/
namespace Oath.X64.LLVM.Calls
open Arch
open Oath.X64.LLVM.Target (File Image Value)
set_option backward.match.sparseCases false
variable {b : World} {j : Option Continuation} {q : Bank} {m : Machine} {a : Address}
  {i : Int} {d : GP} {w : Nat} {x : Expr}

theorem prefix_load {m : ByteMap} {x : Nat} (h : m.load p 8 = some x) :
    m.load p 4 = some (x%2^32) := by
  have part (n a y) (ok : m.gather a (n+4) = some y) :
      m.gather a n = some (y%256^n) := by
    induction n generalizing a y with
    | zero => rw [Nat.pow_zero,Nat.mod_one]; rfl
    | succ n ih =>
      rw [Nat.succ_add,ByteMap.gather] at ok
      obtain ⟨c,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨u,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      rw [ByteMap.gather,hit,ih _ _ tail,Nat.pow_succ',
        split_word _ _ _ (by decide : 0 < 256) (Nat.pow_pos (by decide))]
      simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < 256),
        Nat.mod_eq_of_lt c.byte.toNat_lt,Nat.div_eq_of_lt c.byte.toNat_lt,Nat.zero_add,bind,pure,Option.bind]
  unfold ByteMap.load at h ⊢
  split at h <;> try contradiction
  rename_i cover
  have small : m.covers Cell.r p 4 = true := by
    obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp cover
    have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp size).2
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true
      (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) p) bound)⟩,
      List.all_eq_true.mpr (fun k hk => List.all_eq_true.mp all _ (List.mem_range.mpr
        (Nat.lt_of_lt_of_le (List.mem_range.mp hk) (by decide : 4 ≤ 8))))⟩
  rw [ite_eq_left small]
  exact part 4 p x h

def savedWord (s : File) (a : Address) (w : Nat) : Option Expr := do
  let some (.stack i) := s.pointer a | none
  let v ← s.lookup i 64
  let .word x ← v.narrow w | none
  guard (i < 0 ∧ (w = 32 ∨ w = 64))
  return x

theorem savedRead (v : Valid b j q m) (ok : savedWord q.file a w = some x) :
    ∃ p y, m.core.address a = .ok p ∧ m.core.mem.load p 8 = some y ∧
      y%2^w = x.eval b.arg ∧ y < 2^64 ∧ (w = 32 ∨ w = 64) := by
  unfold savedWord at ok
  split at ok <;> try contradiction
  rename_i i ptr
  obtain ⟨_,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,den,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases z <;> try contradiction
  simp only [guard] at eq
  split at eq <;> try contradiction
  rename_i good
  cases eq
  obtain ⟨p,addr,holds,_⟩ := v.rel.pointer ptr
  obtain ⟨y,hit,val,lt⟩ := v.rel.mem.lookup read
  have loc : p = b.addr i := by rw [World.addr,ite_eq_left good.1]; exact holds
  rw [loc] at addr
  exact ⟨_,_,addr,hit,low_word val den,lt,good.2⟩

theorem narrowRead (v : Valid b j q m) (ok : savedWord q.file a w = some x) :
    m.read (.mem a w) = .ok (x.eval b.arg) := by
  obtain ⟨_,y,addr,hit,eq,lt,good⟩ := savedRead v ok
  rw [← eq]
  rcases good with rfl|rfl
  · change (do return ← m.core.load (← m.core.address a) 32) = _
    rw [addr]
    exact congrArg (need .read) (prefix_load hit)
  · change (do return ← m.core.load (← m.core.address a) 64) = _
    rw [addr,Nat.mod_eq_of_lt lt]
    exact congrArg (need .read) hit

def Spill (s : File) (a : Address) (i : Int) :=
  s.pointer a = some (.stack i) ∧ -4088 ≤ i ∧ i+16 ≤ 0 ∧ (i+8)%16 = 0 ∧ s.sp ≤ i ∧
    (s.jump.all fun t => i+16 ≤ t.buffer || t.buffer+256 ≤ i) = true
instance (s a i) : Decidable (Spill s a i) := by unfold Spill; infer_instance

theorem addresses (v : Valid b j q m) (good : Spill q.file a i) :
    m.core.address a = .ok (b.addr i) ∧ b.addr i%16 = 0 ∧ b.addr (i+8) = b.addr i+8 ∧
    File.allocated i 64 ∧ File.allocated (i+8) 64 := by
  obtain ⟨h,lo,hi,align,_⟩ := good
  obtain ⟨_,addr,den,_⟩ := v.rel.pointer h
  change _ = ptr b.sp i at den
  rw [den] at addr
  have a2 : i+8 < 0 := Int.lt_of_lt_of_le (Int.add_lt_add_left (by decide : (8 : Int) < 16) i) hi
  have a1 : i < 0 := Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 8)) a2
  have first : Loops.Within (-4096) i 8 :=
    ⟨Int.le_trans (by decide : (-4096 : Int) ≤ -4088) lo,a1,Int.le_of_lt a2⟩
  rw [World.addr,World.addr,ite_eq_left a1,ite_eq_left a2]
  exact ⟨addr,Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (v.rel.layout.call _ lo (Int.le_of_lt a1) align).1).2,
    v.safe.geo.linear i 8 first,.inl first,.inl
      ⟨Int.le_trans first.1 (Int.le_add_of_nonneg_right (by decide)),a2,by rw [Int.add_assoc]; exact hi⟩⟩

def spill (e : Image) (q : Bank) (vex : Bool) (a : Address) (src : Nat) :
    Option (Transition e q (basic vex .movaps [.mem a 128,.vec src 128])) := do
  let some (.stack i) := q.file.pointer a | none
  let .input x w := q.file.xmm src | none
  if h : Spill q.file a i ∧ src < 16 ∧ w ≤ 64 ∧ q.file.xmm src = .input x w then
    let cs := Target.store (Target.store q.file.cells ⟨i,64,.input x w⟩) ⟨i+8,64,.unknown⟩
    return exactOp e q _ {q with file := {q.file with cells := cs}} rfl (by
      intro b j m _ _ v
      obtain ⟨addr,aligned,adj,al,ah⟩ := addresses v h.1
      let r : GP := ⟨src,h.2.1⟩
      let bits := (m.vec r).bits%2^128
      have low : Holds b (bits%2^64) (.input x w) := by
        have den := v.rel.vec r
        rw [show q.file.xmm r.val = .input x w from h.2.2.2] at den
        change bits%2^64%2^w = _
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h.2.2.1),vec_low _ (Nat.le_trans h.2.2.1
          (by decide : 64 ≤ 128)) (Nat.le_trans h.2.2.1 (by decide : 64 ≤ 128))]
        exact den
      obtain ⟨u,st,mem⟩ := v.rel.mem.store v.rel.layout al (.inr (.inr (.inr rfl))) low
      obtain ⟨t,put,post⟩ := mem.store v.rel.layout ah (.inr (.inr (.inr rfl)))
        (v := bits/2^64) (d := .unknown) trivial
      have safe := (v.safe.keep st (v.safe.geo.privateCell v.rel.layout al)).keep put
        (v.safe.geo.privateCell v.rel.layout ah)
      rw [adj] at put
      have write : m.write vex (.mem a 128) bits true = .ok {m with core := {m.core with mem := t}} := by
        delta Machine.write
        simp only [ite_eq_right (by decide : ¬128 ≤ 64),addr,show 128/8 = 16 from rfl,
          aligned,show 128/64 = 2 from rfl,ByteMap.storeChunks,st,put,bind,pure,Except.bind,
          Option.bind]; rfl
      refine ⟨{m with core := {m.core with mem := t}},?_,{v with rel := {v.rel with mem := post},safe}⟩
      change (do let y ← m.read (.vec src 128) true; return Plan.exact (← m.write vex (.mem a 128) y true)) = _
      have read : m.read (.vec src 128) true = .ok bits := read_vec m r 128
      rw [read]; simp only [bind,pure,Except.bind,Except.pure,write])
  else none

def reload (e : Image) (q : Bank) (vex : Bool) (d : Nat) (a : Address) :
    Option (Transition e q (basic vex .movaps [.vec d 128,.mem a 128])) := do
  let some (.stack i) := q.file.pointer a | none
  let some (.input x w) := q.file.lookup i 64 | none
  if h : Spill q.file a i ∧ d < 16 ∧ w ≤ 64 ∧ q.file.lookup i 64 = some (.input x w) ∧
      q.file.lookup (i+8) 64 = some .unknown then
    let r : GP := ⟨d,h.2.1⟩
    return exactOp e q _ (q.put r w 1 (fun _ => x)) rfl (by
      intro b j m _ _ v
      obtain ⟨addr,aligned,adj,_⟩ := addresses v h.1
      obtain ⟨lo,rl,den,_⟩ := v.rel.mem.lookup h.2.2.2.1
      obtain ⟨hi,rh,_⟩ := v.rel.mem.lookup h.2.2.2.2
      rw [adj] at rh
      let z := lo+2^64*(hi+2^64*0)
      have read : m.read (.mem a 128) true = .ok z := by
        change (do
          let p ← m.core.address a
          if true && p%16 != 0 then throw Fault.address
          need .read (m.core.mem.loadChunks p 2)) = _
        simp only [addr,aligned,ByteMap.loadChunks,rl,rh,bind,pure,Except.bind,Option.bind]; rfl
      refine ⟨m.put r vex 128 z,?_,?_⟩
      · change (do let y ← m.read (.mem a 128) true; return Plan.exact (← m.write vex (.vec d 128) y true)) = _
        delta Machine.write
        simp only [read,State.index,dite_eq_left h.2.1,bind,pure,Except.bind,Except.pure]; rfl
      · have le := Nat.le_trans h.2.2.1 (by decide : 64 ≤ 128)
        apply v.put _ _ _ _ le Nat.zero_lt_one
        intro k hk
        rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk),lowLane _ le]
        change z%2^128%2^w = _
        unfold z
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le),
          ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h.2.2.1),
          Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h.2.2.1)]
        exact den)
  else none

def scalarStore (e : Image) (q : Bank) (vex : Bool) (a : Address) (w : Nat) (src : Operand)
    (le : w ≤ 64) : Option (Transition e q (fun m => transport m vex w (.mem a w) src)) := do
  let x ← (q.file.readFP w src).attach
  let ptr ← (q.file.pointer a).attach
  let i ← (File.slot ptr.val).attach
  let out ← (q.file.save ptr.val w (.word x.val)).attach
  if h : File.allocated i.val w then
    return exactOp e q _ (q.forget out.val) rfl (by
      intro b j m _ _ v
      obtain ⟨p,addr,holds,_⟩ := v.rel.pointer ptr.property
      obtain ⟨y,read,low⟩ := v.rel.readFP le x.property
      obtain ⟨s,st,r⟩ := v.rel.save out.property holds (x := Lane.copy w y) ((Nat.mod_mod ..).trans low)
      have write := Loops.stored st
      rw [slot_addr holds i.property] at write
      refine ⟨_,?_,v.forget r (v.safe.keep write (v.safe.geo.privateCell v.rel.layout h))⟩
      delta transport storeLane Machine.write State.write
      simp only [read,ite_eq_left le,addr,bind,
        pure,Except.bind,Except.pure,st])
  else none

def scalarLoad (e : Image) (q : Bank) (vex : Bool) (d w : Nat) (src : Operand)
    (le : w ≤ 64) (merge : Bool) :
    Option (Transition e q (fun m => do
      let x := Lane.copy w (← m.read src)
      return .exact (← m.write vex (.vec d 128) (if merge then Ymm.merge w 0 x else x)))) := do
  let x ← (q.file.readFP w src).attach
  if hd : d < 16 then
    let dest : GP := ⟨d,hd⟩
    return exactOp e q _ (q.put dest w 1 (fun _ => x.val)) rfl (by
      intro b j m _ _ v
      obtain ⟨y,read,low⟩ := v.rel.readFP le x.property
      let z := if merge then Ymm.merge w 0 (Lane.copy w y) else Lane.copy w y
      refine ⟨m.put dest vex 128 z,?_,?_⟩
      · delta Machine.write
        simp only [read,State.index,dite_eq_left hd,bind,pure,Except.bind,Except.pure]; rfl
      have sm := Nat.le_trans le (by decide : 64 ≤ 128)
      apply v.put _ _ _ _ sm Nat.zero_lt_one
      intro i hi
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),lowLane _ sm]
      change z%2^128%2^w = _
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ sm)]
      unfold z
      split
      · rw [Ymm.merge,Nat.add_mul_mod_self_left,Nat.mod_mod,Lane.copy,Nat.mod_mod]; exact low
      · exact (Nat.mod_mod ..).trans low)
  else none

def bitsOut (e : Image) (q : Bank) (vex : Bool) (d w : Nat) (a : Operand) (le : w ≤ 64) :
    Option (Transition e q (fun m => transport m vex w (.reg d w) a)) := do
  let x ← (q.file.readFP w a).attach
  let out ← (q.file.put d w false (.word x.val)).attach
  return exactOp e q _ (q.forget out.val) rfl (by
    intro b j m _ _ v
    obtain ⟨y,read,low⟩ := v.rel.readFP le x.property
    obtain ⟨s,st,r⟩ := v.rel.put out.property (x := Lane.copy w y) ((Nat.mod_mod ..).trans low)
    have same := Loops.writeReg _ _ _ _ _ s st
    refine ⟨_,?_,v.forget r (same.symm ▸ v.safe : Loops.Safe b (-4096) s.mem)⟩
    delta transport storeLane Machine.write
    simp only [read,bind,pure,Except.bind,Except.pure,st])

end Oath.X64.LLVM.Calls
