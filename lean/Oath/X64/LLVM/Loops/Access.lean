import Oath.X64.LLVM.Loops.Bits

namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Value)
set_option backward.match.sparseCases false
variable {b : World} {f : File} {j : Option Continuation} {n : Nat} {m : Machine}
  {s : Frame} {t : Heap} {c : Context}

theorem equivalent (eq : norm x = norm y) (ρ : Inputs) : x.eval ρ = y.eval ρ := by
  rw [← norm_eval ρ x,eq,norm_eval]

def indexOK (f : File) (i : Nat) (x : Expr) :=
  (f.scalar 64 (.reg i 64)).any (fun v => decide (norm v = norm x))

theorem component (r : Rel b j n f m) (ok : indexOK f i x) :
    m.core.component (some i) = .ok (x.eval b.arg) := by
  unfold indexOK at ok
  cases h : f.scalar 64 (.reg i 64) <;> rw [h] at ok <;> try contradiction
  rename_i v
  have eq : decide (norm v = norm x) = true := ok
  have val := (r.num rfl h).1
  rw [equivalent (of_decide_eq_true eq)] at val
  exact val

def localAddr (a k : Nat) (off : Int) : Address := ⟨false,some a,some k,1,off⟩

def localOK (s : Frame) (a k : Nat) (off : Int) (x : Expr) :=
  match s.file.gp a with
  | .stack p => decide (a < 16 ∧ s.base = some (p+off)) && indexOK s.file k x
  | _ => false

theorem localAddress (r : HoldsAt b c j n t s m)
    (resident : Resident b c.lo m.core.mem s.base (.array size data))
    (ok : localOK s a k off x) (lt : x.eval b.arg < size) :
    ∃ i, s.base = some i ∧ m.core.address (localAddr a k off) = .ok (ptr b.sp i+x.eval b.arg) := by
  unfold localOK at ok
  split at ok <;> try contradiction
  next p hp =>
    obtain ⟨check,idx⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,eq⟩ := of_decide_eq_true check
    have base : m.core.component (some a) = .ok (ptr b.sp p) := reg64 r.rel ha hp
    rw [eq] at resident
    cases resident with
    | array span read =>
      refine ⟨_,eq,?_⟩
      simp only [localAddr,State.address,Bool.false_eq_true,ite_false,base,component r.rel idx,
        bind,pure,Except.bind,Except.pure,Int.natCast_one,Int.mul_one]
      rw [Int.add_right_comm,Int.add_assoc,ptr_add,← Int.add_assoc,
        r.safe.geo.index span lt]

def sliceAddr (a k : Nat) : Address := ⟨false,some a,some k,4,0⟩

theorem sliceAddress (r : Rel b j n f m) (base : indexOK f a p) (index : indexOK f k i)
    (small : p.eval b.arg + i.eval b.arg*4 < 2^64) :
    m.core.address (sliceAddr a k) = .ok (p.eval b.arg + i.eval b.arg*4) := by
  simp only [sliceAddr,State.address,Bool.false_eq_true,ite_false,component r base,component r index,
    bind,pure,Except.bind,Except.pure]
  rw [← Int.natCast_mul,← Int.natCast_add]
  exact congrArg Except.ok (ptr_zero _ small)

theorem readByte (r : HoldsAt b c j n t s m)
    (eq : s.events = .read (.array size) x y :: es) (ok : localOK s a k off x) :
    m.core.read (.mem (localAddr a k off) 8) = .ok (y.eval b.arg) ∧ y.eval b.arg < 256 ∧
      Pending b c m.core.mem s.base es t := by
  obtain ⟨_,_,resident,step,tr⟩ := r.head eq
  cases step with
  | read reg lt val =>
    have small := reg.small lt
    cases reg with
    | array _ _ =>
      obtain ⟨i,base,addr⟩ := localAddress r resident ok lt
      refine ⟨?_,val.symm ▸ small,.inr ⟨_,resident,tr⟩⟩
      rw [base] at resident
      cases resident with
      | array _ read =>
        dsimp only [State.read]
        rw [addr,val]
        exact congrArg (need .read) (read _ lt)

def movzx (s : Frame) (c : Context) (d a k : Nat) (off : Int) :
    Option (Transition c s .movzx [.reg d 32,.mem (localAddr a k off) 8]) :=
  match he : s.events with
  | .read (.array _) i x :: es =>
    match eq : s.file.put d 32 false (.word x) with
    | none => none
    | some u =>
      if ok : localOK s a k off i then some ⟨{s.set u with events := es},by
        intro b j n t m _ r
        obtain ⟨get,small,pending⟩ := readByte r he ok
        obtain ⟨z,put,rel⟩ := r.rel.put eq (x := x.eval b.arg)
          (Nat.mod_eq_of_lt (Nat.lt_trans small (by decide)))
        have same := writeReg _ _ _ _ _ _ put
        refine ⟨z,?_,rel,same.symm ▸ r.safe,same.symm ▸ pending,noFlag _ _⟩
        change m.core.pair .movzx _ _ = _
        unfold State.pair
        rw [get]; exact put⟩
      else none
  | _ => none

def cmpSlice (s : Frame) (c : Context) (a k d : Nat) :
    Option (Transition c s .cmp [.mem (sliceAddr a k) 32,.reg d 32]) :=
  match he : s.events,hy : s.file.scalar 32 (.reg d 32) with
  | .read (.slice p _) i x :: es,some y =>
    if ok : indexOK s.file a p = true ∧ indexOK s.file k i = true ∧ s.base = none then
      some ⟨{s.set {s.file with flags := .compare 32 x y} with events := es},by
        intro b j n t m _ r
        obtain ⟨_,_,resident,step,tr⟩ := r.head he
        cases step with
        | read reg lt val =>
          have small := reg.small lt
          cases reg with
          | slice base len _ _ =>
            have pending : Pending b c m.core.mem s.base es t := .inr ⟨_,resident,tr⟩
            rw [ok.2.2,← base] at resident
            rw [Area.size,len] at lt
            have load := r.safe.read resident lt
            have bound := (ByteMap.load_allowed load (by decide : 0 < 4)).1
            have addr := sliceAddress r.rel ok.1 ok.2.1
              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) bound)
            have read : m.core.read (.mem (sliceAddr a k) 32) = .ok (x.eval b.arg) := by
              dsimp only [State.read]
              rw [addr,val]
              exact congrArg (need .read) load
            obtain ⟨rhs,hi⟩ := r.rel.rhs rfl hy
            have flag := cmp_ok b.arg (x := x) (y := y) (by decide : 0 < 32)
              (val.symm ▸ small) hi
            refine ⟨_,?_,r.rel.withFlags flag,r.safe,pending,noFlag _ _⟩
            change cmp m.core false (.mem (sliceAddr a k) 32) (.reg d 32) = _
            rw [cmp,read,Operand.width,rhs]; rfl⟩
    else none
  | _,_ => none

def writable (s : Frame) (size : Nat) :=
  s.base.any fun p => decide (Clear s.file.cells p size ∧ s.file.sp ≤ p ∧
    (s.file.jump.all fun j => p+size ≤ j.buffer || j.buffer+256 ≤ p) = true)

theorem writeByte (r : HoldsAt b c j n t s m)
    (resident : Resident b c.lo m.core.mem s.base h)
    (step : Touch b.arg h (.write size i x) h') (tail : Trace b.arg h' es t)
    (ok : localOK s a k off i) (free : writable s size) :
    ∃ out, m.core.write (.mem (localAddr a k off) 8) (x.eval b.arg) =
        .ok {m.core with mem := out} ∧ Safe b c.lo out ∧ Memory b s.file.cells out ∧
        Pending b c out s.base es t := by
  cases step with
  | write lt small =>
    obtain ⟨p,hp,addr⟩ := localAddress r resident ok lt
    rw [hp] at resident
    unfold writable at free
    rw [hp] at free
    obtain ⟨out,st,safe,mem,here⟩ := r.safe.write r.rel.mem resident (of_decide_eq_true free).1 lt small
    refine ⟨out,?_,safe,mem,.inr ⟨_,hp.symm ▸ here,tail⟩⟩
    delta State.write
    dsimp only
    rw [addr]
    simp only [bind,Except.bind,State.store,show 8/8 = 1 by decide,st]; rfl

def store8 (s : Frame) (c : Context) (a k : Nat) (off : Int) (d : Nat) :
    Option (Transition c s .mov [.mem (localAddr a k off) 8,.reg d 8]) :=
  match he : s.events,hx : s.file.scalar 8 (.reg d 8) with
  | .write size i y :: es,some x =>
    if ok : localOK s a k off i = true ∧ writable s size = true ∧ norm x = norm y then
      some ⟨{s with events := es},by
        intro b j n t m _ r
        obtain ⟨_,_,resident,step,tail⟩ := r.head he
        obtain ⟨out,write,safe,mem,pending⟩ := writeByte r resident step tail ok.1 ok.2.1
        have read := (r.rel.rhs rfl hx).1
        refine ⟨{m.core with mem := out},?_,{r.rel with mem},safe,pending,r.flags⟩
        change m.core.pair .mov _ _ = _
        delta State.pair
        dsimp only [Operand.width]
        rw [read,equivalent ok.2.2]; exact write⟩
    else none
  | _,_ => none

def or8 (s : Frame) (c : Context) (a k : Nat) (off : Int) (d : Nat) :
    Option (Transition c s .or [.mem (localAddr a k off) 8,.reg d 8]) :=
  match he : s.events,hx : s.file.scalar 8 (.reg d 8) with
  | .read (.array n) i old :: .write size j y :: es,some x =>
    if ok : localOK s a k off i = true ∧ localOK s a k off j = true ∧ writable s size = true ∧
        n = size ∧ norm (.bin .bor 8 old x) = norm y then
      some ⟨{s.set {s.file with flags := .unknown} with events := es},by
        intro b j n t m _ r
        obtain ⟨read,_,_⟩ := readByte r he ok.1
        obtain ⟨_,_,resident,step,tail⟩ := r.head he
        cases step
        cases tail with
        | cons st tr =>
          obtain ⟨out,write,safe,mem,pending⟩ := writeByte r resident st tr ok.2.1 ok.2.2.1
          have rhs := (r.rel.rhs rfl hx).1
          have value : Word.bits (· || ·) 8 (old.eval b.arg) (x.eval b.arg) = y.eval b.arg :=
            (bitwise ..).trans (equivalent ok.2.2.2.2 b.arg)
          let g := Flags.logic 8 (y.eval b.arg)
          refine ⟨{m.core with flags := g,mem := out},?_,{r.rel.withFlags (unknown _ g) with mem},
            safe,pending,noFlag _ _⟩
          have addr : ∃ addr, m.core.address (localAddr a k off) = .ok addr ∧
              m.core.mem.store addr 1 (y.eval b.arg) = some out := by
            dsimp only [State.write] at write
            cases eq : m.core.address (localAddr a k off) <;> rw [eq] at write <;> try contradiction
            exact ⟨_,rfl,stored (s := m.core) (w := 8) (u := {m.core with mem := out}) write⟩
          obtain ⟨addr,eq,store⟩ := addr
          change m.core.logical .or (.mem (localAddr a k off) 8) (.reg d 8) = _
          delta State.logical
          simp only [read,Operand.width,rhs,bind,Except.bind,value]
          have same : ({m.core with flags := g} : State).address (localAddr a k off) = _ := eq
          change ({m.core with flags := g} : State).write (.mem (localAddr a k off) 8) _ = _
          delta State.write
          dsimp only
          rw [same]
          simp only [bind,Except.bind,State.store,show 8/8 = 1 by decide,store]; rfl⟩
    else none
  | _,_ => none

end Oath.X64.LLVM.Loops
