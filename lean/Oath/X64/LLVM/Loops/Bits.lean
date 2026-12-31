import Oath.X64.LLVM.Loops.Stack

/- A byte write need not define the other seven bytes. Keep just the
   low byte through copies when the old register was opaque. INC exposes
   only OF, and BT exposes only CF, to this part of the checker. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Value)
set_option backward.match.sparseCases false
variable {b : World} {f : File} {j : Option Continuation} {n : Nat} {m : Machine}

def byte (f : File) (i : Nat) (x : Expr) := f.set i (.input (norm (.cut 8 x)) 8)

theorem byte_ok (r : Rel b j n f m) (valid : i < 16 ∧ i ≠ 4)
    (eq : v = x.eval b.arg) :
    Rel b j n (byte f i x) {m with core := m.core.put ⟨i,valid.1⟩ v 8} := by
  obtain ⟨_,read,_⟩ := r.gp ⟨i,valid.1⟩
  obtain ⟨y,hit,_,low⟩ := Regs.write_low read (.inl rfl) v
  apply r.set _ valid.2 hit
  change y.toNat%2^8 = (norm (.cut 8 x)).eval b.arg
  rw [low,eq,norm_eval,Expr.eval]

def move8 (s : Frame) (c : Context) (i : Nat) (a : Operand) :
    Option (Transition c s .mov [.reg i 8,a]) :=
  match eq : s.file.scalar 8 a with
  | none => none
  | some x =>
    if ok : i < 16 ∧ i ≠ 4 ∧ Target.source 8 a = true then
      some ⟨s.set (byte s.file i x),by
        intro b j n t m _ r
        have get := (r.rel.rhs ok.2.2 eq).1
        refine ⟨_,?_,byte_ok r.rel ⟨ok.1,ok.2.1⟩ rfl,r.safe,r.pending,noFlag _ _⟩
        change m.core.pair .mov (.reg i 8) a = _
        delta State.pair State.write
        simp only [Operand.width,get,State.index,dite_eq_left ok.1,bind,Except.bind]
        rfl⟩
    else none

def copyLow (s : Frame) (c : Context) (d i : Nat) :
    Option (Transition c s .mov [.reg d 32,.reg i 32]) :=
  match eq : s.file.scalar 8 (.reg i 8) with
  | none => none
  | some x =>
    if ok : i < 16 ∧ d < 16 ∧ d ≠ 4 then some ⟨s.set (s.file.set d (.input x 8)),by
      intro b j n t m _ r
      obtain ⟨hi,hd,ne⟩ := ok
      let a : GP := ⟨i,hi⟩
      let dest : GP := ⟨d,hd⟩
      obtain ⟨v,hv,_⟩ := r.rel.gp a
      have low := (r.rel.num rfl eq).1
      change (State.index i >>= fun reg => m.core.gp reg 8) = .ok (x.eval b.arg) at low
      simp only [State.gp,State.index,dite_eq_left hi,Regs.read,show (⟨i,hi⟩ : GP) = a from rfl,
        hv,Option.map_some,need,bind,Except.bind,Bool.false_eq_true,ite_false,Nat.div_one,Except.ok.injEq] at low
      have write : ∃ y, (m.core.regs.write dest 32 (v.toNat%2^32)).value dest = some y ∧
          Holds b y.toNat (.input x 8) := by
        obtain ⟨y,hy,yy⟩ := Option.map_eq_some_iff.mp
          (Regs.write32 m.core.regs dest (v.toNat%2^32))
        refine ⟨y,hy,?_⟩
        change y.toNat%2^8 = _
        rw [yy,Nat.mod_mod,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 8 ≤ 32)),low]
      obtain ⟨y,hy,den⟩ := write
      refine ⟨_,?_,r.rel.set dest ne hy den,r.safe,r.pending,noFlag _ _⟩
      change m.core.pair .mov (.reg d 32) (.reg i 32) = _
      delta State.pair State.source State.read State.write
      simp only [State.gp,State.index,dite_eq_left hi,
        Regs.read,show (⟨i,hi⟩ : GP) = a from rfl,hv,Option.map_some,need,bind,Except.bind,
        Bool.false_eq_true,ite_false,Nat.div_one,dite_eq_left hd]; rfl⟩
    else none

def setByte (s : Frame) (c : Context) (cc i : Nat) :
    Option (Transition c s (.setcc cc) [.reg i 8]) :=
  match eq : predicate s (cc/2) with
  | some (.bin .eq w a x) =>
    let z := Expr.bin (if cc%2 == 0 then .eq else .ne) w a x
    if ok : i < 16 ∧ i ≠ 4 then some ⟨s.set (byte s.file i z),by
      intro b j n t m _ r
      obtain ⟨v,get,den⟩ := Option.map_eq_some_iff.mp (pred_ok r eq)
      let bit := if cc%2 == 0 then v else !v
      have val : bit.toNat = z.eval b.arg := by
        unfold bit z
        split
        · exact den
        · change v.toNat = (decide (a.eval b.arg = x.eval b.arg)).toNat at den
          by_cases same : a.eval b.arg = x.eval b.arg <;> cases v <;>
            simp only [Expr.eval,Op.run,same,decide_true,decide_false,ne_eq] at den ⊢ <;>
            first | rfl | contradiction
      refine ⟨_,?_,byte_ok r.rel ok val,r.safe,r.pending,noFlag _ _⟩
      change m.core.single (.setcc cc) (.reg i 8) = _
      delta State.single State.write
      simp only [State.condition,Flags.condition,get,Option.map_some,need,bind,Except.bind,
        State.index,dite_eq_left ok.1]; rfl⟩
    else none
  | _ => none

def orByte (s : Frame) (c : Context) (d i : Nat) :
    Option (Transition c s .or [.reg d 8,.reg i 8]) :=
  match hx : s.file.scalar 8 (.reg d 8),hy : s.file.scalar 8 (.reg i 8) with
  | some x,some y =>
    let z := Expr.bin .bor 8 x y
    if ok : d < 16 ∧ d ≠ 4 then some ⟨s.set (byte {s.file with flags := .zero 8 z} d z),by
      intro b j n t m _ r
      have left := (r.rel.num rfl hx).1
      have right := (r.rel.rhs rfl hy).1
      let v := Word.bits (· || ·) 8 (x.eval b.arg) (y.eval b.arg)
      have value : v = z.eval b.arg := bitwise ..
      have flags : FlagsOK b.arg (.zero 8 z) (Flags.logic 8 v) :=
        zero_ok (by rw [← value]; rfl)
      refine ⟨_,?_,byte_ok (r.rel.withFlags flags) ok value,r.safe,r.pending,noFlag _ _⟩
      change m.core.logical .or (.reg d 8) (.reg i 8) = _
      delta State.logical State.write
      simp only [left,Operand.width,right,bind,Except.bind,State.index,
        dite_eq_left ok.1]; rfl⟩
    else none
  | _,_ => none

theorem shift8 (g : Flags) (small : x < 2^8) (count : k < 8) :
    (shift .shl g 8 x k).1 = Op.shl.run 8 x k := by
  have lt : k < 32 := Nat.lt_trans count (by decide)
  have raw : shiftCount 8 k = k := Nat.mod_eq_of_lt lt
  by_cases zero : k = 0
  · subst k
    rw [shift_zero _ _ _ _ _ raw,Op.run,Nat.shiftLeft_eq,Nat.pow_zero,Nat.mul_one,Nat.mod_eq_of_lt small]
  · simp only [shift,raw,Nat.beq_eq_true_eq,zero,ite_false,ite_true,Op.run,Nat.shiftLeft_eq]

def shlByte (s : Frame) (c : Context) (d i : Nat) :
    Option (Transition c s .shl [.reg d 8,.reg i 8]) :=
  match hx : s.file.scalar 8 (.reg d 8),hy : s.file.scalar 8 (.reg i 8) with
  | some x,some y =>
    let z := Expr.bin .shl 8 x y
    if ok : d < 16 ∧ d ≠ 4 ∧ (norm y).top < 8 then
      some ⟨s.set (byte {s.file with flags := .unknown} d z),by
        intro b j n t m _ r
        obtain ⟨left,small⟩ := r.rel.num rfl hx
        have right := (r.rel.num rfl hy).1
        have lt := Nat.lt_of_le_of_lt ((norm y).bounded b.arg) ok.2.2
        rw [norm_eval] at lt
        let pair := shift .shl m.core.flags 8 (x.eval b.arg) (y.eval b.arg)
        have val : pair.1 = z.eval b.arg := shift8 m.core.flags small lt
        refine ⟨_,?_,byte_ok (r.rel.withFlags (unknown _ pair.2)) ⟨ok.1,ok.2.1⟩ val,
          r.safe,r.pending,noFlag _ _⟩
        change m.core.shiftOp .shl (.reg d 8) (.reg i 8) = _
        delta State.shiftOp State.write
        simp only [left,right,bind,Except.bind,ite_true,pure,Except.pure,
          State.index,dite_eq_left ok.1]; rfl⟩
    else none
  | _,_ => none

theorem singleBit (lt : k < 8) (x : Nat) :
    (Word.bit x (k%32)).toNat =
      (decide (BIR.Generic.bits (· && ·) 8 x (Op.shl.run 8 1 k) ≠ 0)).toNat := by
  have small : 2^k < 2^8 := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ lt) : 2^k ≤ 2^7) (by decide)
  rw [Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide : 8 < 32)),Op.run,Nat.one_shiftLeft,
    Nat.mod_eq_of_lt small]
  simp only [ne_eq,column _ _ _ lt]
  cases Word.bit x k <;> rfl

def bt (s : Frame) (c : Context) (d i : Nat) :
    Option (Transition c s .bt [.reg d 32,.reg i 32]) :=
  match hx : s.file.scalar 32 (.reg d 32),hy : s.file.scalar 32 (.reg i 32) with
  | some x,some y =>
    let z := Expr.bin .ne 8 (.bin .band 8 x (.bin .shl 8 (.lit 1) y)) (.lit 0)
    if ok : (norm y).top < 8 then
      some ⟨s.special {s.file with flags := .unknown} 1 z,by
        intro b j n t m _ r
        have left := (r.rel.num rfl hx).1
        have right := (r.rel.num rfl hy).1
        have lt := Nat.lt_of_le_of_lt ((norm y).bounded b.arg) ok
        rw [norm_eval] at lt
        let g : Flags := {cf := some (Word.bit (x.eval b.arg) (y.eval b.arg%32)),zf := m.core.flags.zf}
        refine ⟨_,?_,r.rel.withFlags (unknown _ g),r.safe,r.pending,?_⟩
        · change m.core.bitOp .bt (.reg d 32) (.reg i 32) = _
          delta State.bitOp State.bitBase
          simp only [left,right,bind,pure,Except.bind,Except.pure,ite_true]
          rfl
        · intro k a tag
          cases Option.some.inj tag
          exact congrArg some (singleBit lt _)⟩
    else none
  | _,_ => none

-- A zero-extended induction register may be incremented at 64 bits.
-- Reuse the source width only after proving the narrowed sum fits.
def increment (fs : Facts) (x : Expr) (w : Nat) :
    {z : Expr // ∀ ρ, TrueAt fs ρ → z.eval ρ = Op.add.run w (x.eval ρ) 1} :=
  if wide : w = 64 then
    match unitSafe fs 32 (norm x) with
    | .yes fit => ⟨.bin .add 32 (norm x) (.lit 1),by
      intro ρ env
      have ok : (norm x).eval ρ + 1 < 2^32 := fit ρ env
      rw [norm_eval] at ok
      rw [Expr.eval,Expr.eval,norm_eval,Op.run,Op.run,wide,Nat.mod_eq_of_lt ok,
        Nat.mod_eq_of_lt (Nat.lt_trans ok (by decide : 2^32 < 2^64))]⟩
    | .no => ⟨.bin .add w x (.lit 1),fun _ _ => rfl⟩
  else ⟨.bin .add w x (.lit 1),fun _ _ => rfl⟩

def inc (s : Frame) (c : Context) (i w : Nat) : Option (Transition c s .inc [.reg i w]) :=
  match hx : s.file.scalar w (.reg i w) with
  | none => none
  | some x =>
    let a := increment c.facts x w
    let f := {s.file with flags := .unknown}
    let flag := Expr.overflow ⟨w,true⟩ .add x (.lit 1)
    match write : f.put i w false (.word a.val) with
    | none => none
    | some out =>
      if valid : 0 < w ∧ i < 16 then some ⟨s.special out 0 flag,by
        intro b j n t m env r
        have ok := valid.1
        obtain ⟨get,small⟩ := r.rel.num rfl hx
        let pair := m.core.flags.incDec false w (x.eval b.arg)
        have one : (1:Nat) < 2^w := Nat.pow_le_pow_right (by decide : 2 > 0) (show 1 ≤ w from ok)
        have val : pair.1 = (x.eval b.arg+1)%2^w := by
          have eq := alu ok b.arg x (.lit 1) small one false
          rw [Expr.binary_eval] at eq
          exact eq
        have hit : Holds b (pair.1%2^w) (.word a.val) := by
          change pair.1%2^w = a.val.eval b.arg
          rw [val,Nat.mod_mod,a.property _ env]; rfl
        obtain ⟨z,put,rel⟩ := (r.rel.withFlags (unknown _ pair.2)).put write hit
        have result : z = ({m.core with flags := pair.2} : State).put ⟨i,valid.2⟩ pair.1 w := by
          delta State.write at put
          simp only [State.index,dite_eq_left valid.2] at put
          cases put; rfl
        have mem : z.mem = m.core.mem := by rw [result]; rfl
        refine ⟨z,?_,rel,mem.symm ▸ r.safe,mem.symm ▸ r.pending,?_⟩
        · change m.core.unary .inc (.reg i w) = _
          unfold State.unary
          rw [get]; exact put
        · intro k y tag
          cases Option.some.inj tag
          rw [result]
          exact (sum_flags ok b.arg x (.lit 1)).2⟩
      else none

end Oath.X64.LLVM.Loops
