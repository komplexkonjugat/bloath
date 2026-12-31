import Oath.X64.LLVM.Calls.Bank

namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic (FP Produced)
open Arch
open Oath.X64.LLVM.Target (File Image)
set_option backward.match.sparseCases false

abbrev Act := Machine → Effect Plan
def basic (vex : Bool) (op : Mnemonic) (args : List Operand) : Act :=
  fun m => dispatched m vex op args

theorem pack_lt (w : Nat) (xs : Nat → Lane) (n : Nat) :
    (Lane.pack w xs n).value < 2^(n*w) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_lt_one
  | succ n ih =>
    simp only [Lane.pack,Nat.succ_mul,Nat.pow_add]
    rw [Nat.add_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ih _) (by
      rw [← Nat.succ_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _)))

theorem split_word (x a b : Nat) (pa : 0 < a) (pb : 0 < b) :
    x%(a*b) = x%a + a*(x/a%b) := by
  have lt : x%a + a*(x/a%b) < a*b := by
    rw [Nat.add_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ pa) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.mod_lt _ pb))
  conv =>
    lhs; lhs
    rw [← Nat.mod_add_div x a,← Nat.mod_add_div (x/a) b,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem quotient (x a b : Nat) (pa : 0 < a) (pb : 0 < b) :
    x%(a*b)/a = x/a%b := by
  rw [split_word x a b pa pb,Nat.add_mul_div_left _ _ pa,Nat.div_eq_of_lt (Nat.mod_lt _ pa),
    Nat.zero_add]

theorem lane_mod (x : Nat) (fit : (i+1)*w ≤ n) :
    laneBits w (x%2^n) i = laneBits w x i := by
  rw [Nat.succ_mul,Nat.mul_comm i] at fit
  rw [laneBits,laneBits,← quotient _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    ← quotient x _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ fit)]

theorem packed (w : Nat) (xs : Nat → Lane) (lt : i < n) :
    laneBits w (Lane.pack w xs n).value i = (xs i).value%2^w := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|lower
    · rw [Lane.pack,laneBits,Nat.mul_comm w,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (pack_lt ..),Nat.zero_add,Nat.mod_mod]
    · rw [← lane_mod _ (Nat.mul_le_mul_right w lower),Lane.pack,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (pack_lt ..),ih lower]

theorem wrote (r : Ymm) (vex : Bool) (x : Nat) (size : n = 128 ∨ n = 256)
    (fit : (i+1)*w ≤ n) : laneBits w (r.write vex n x).bits i = laneBits w x i := by
  rw [← lane_mod (r.write vex n x).bits fit]
  rcases size with rfl|rfl
  · rw [Ymm.low_write,lane_mod _ fit]
  · have eq : (r.write vex 256 x).bits = x%2^256 := by
      change x%2^128 + 2^128*(x/2^128%2^128) = _
      rw [show 256 = 128+128 from rfl,Nat.pow_add,split_word _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
    rw [eq,Nat.mod_mod,lane_mod _ fit]

theorem first (v : Valid b j q m) {p : Production} (sc : p.scalar = true)
    (base : p.base = m.raise flags) (reply : p.Allowed y) (good : q.ready)
    (free : (single op p.format p.format.width x z).ready q.fresh)
    (den : op.means p.format (x.eval b.arg) (z.eval b.arg) y) :
    Valid (Loops.withArgs b (bindWords b.arg q.fresh (fun _ => y))) j
      ((q.emit (single op p.format p.format.width x z)).put p.dest p.format.width 1
        (names q.fresh p.format.width)) (p.commit y) := by
  have lt := reply.1
  rw [Production.active,ite_eq_left sc] at lt
  have a := v.emit good free (xs := fun _ => y) (fun _ _ => ⟨lt,den⟩)
  have le : p.format.width ≤ 128 := by cases p.format <;> decide
  rw [Production.commit,base,ite_eq_left sc]
  apply (a.raise _).put _ _ _ _ le Nat.zero_lt_one
  intro i hi
  have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  subst i
  have low := (Production.scalar_commit sc reply).1
  rw [Production.commit,Machine.put_same,base,ite_eq_left sc] at low
  rw [lowLane _ le,Loops.withArgs]
  exact low.trans (newWord b.arg q.fresh (fun _ => y) (i := 0) lt).symm

def binaryOp (e : Image) (q : Bank) (vex : Bool) (f : FP) (k : Nat) (d a z : Operand) :
    Option (Transition e q (fun m => arith m vex f k d a z)) := do
  let i ← (Target.vectorIndex d).attach
  let x ← (q.file.readFP f.width a).attach
  let y ← (q.file.readFP f.width z).attach
  let r := single (.arithmetic k 0) f f.width x.val y.val
  if ok : q.ready = true ∧ r.ready q.fresh = true then
    return ⟨(q.emit r).put i.val f.width 1 (names q.fresh f.width),Nat.le_add_right ..,by
      intro b j m _ _ v
      obtain ⟨_,dst⟩ := vecIndex i.property
      have size : f.width ≤ 64 := by cases f <;> decide
      obtain ⟨keep,kl,left⟩ := v.rel.readFP size x.property
      obtain ⟨raw,kr,right⟩ := v.rel.readFP size y.property
      let u := SSE.arithmetic f k (Lane.copy f.width keep) (Lane.copy f.width raw)
      let p : Production := ⟨m.raise u.status,i.val,vex,128,f,true,keep,u.value⟩
      have val : p.usual = f.binary k (x.val.eval b.arg) (y.val.eval b.arg) := by
        change (SSE.arithmetic f k _ _).value % 2^f.width = f.binary _ _ _
        rw [arithmetic_value,left,right,Nat.mod_eq_of_lt (FP.binary_lt ..)]
      refine ⟨.produce p,?_,?_⟩
      · simp only [arith,dst,kl,kr,State.index,dite_eq_left i.val.isLt,Fin.eta,bind,pure,Except.bind,Except.pure]
        rfl
      rintro t ⟨bits,reply,rfl⟩
      have den := (Production.scalar_iff (p := p) rfl).mp reply
      rw [val] at den
      exact ⟨_,oldWords ..,first v (p := p) (flags := u.status) rfl rfl reply ok.1 ok.2 den⟩⟩
  else none

def unaryOp (e : Image) (q : Bank) (f : FP) (k : Nat) :
    Option (Transition e q (fun m => Extra.exec m (.unary f k))) := do
  let some (.word x) := (q.file.xmm 0).narrow f.width | none
  let r := single (.unary k) f f.width x x
  if ok : q.ready = true ∧ r.ready q.fresh = true ∧
      (q.file.xmm 0).narrow f.width = some (.word x) then
    return ⟨(q.emit r).put 0 f.width 1 (names q.fresh f.width),Nat.le_add_right ..,by
      intro b j m _ _ v
      let p := Structural.Numeric.unary m f k
      refine ⟨.produce p,rfl,?_⟩
      rintro t ⟨y,reply,rfl⟩
      have den := (Structural.Numeric.unary_choices m f k).mp reply
      rw [low_word (v.rel.vec 0) ok.2.2] at den
      exact ⟨_,oldWords ..,first v (p := p) (flags := Structural.Numeric.status f k
        ((m.vec 0).low.val % 2^f.width) (f.math k ((m.vec 0).low.val % 2^f.width)))
        rfl rfl reply ok.1 ok.2.1 den⟩⟩
  else none

theorem vec_get (v : Valid b j q m) (hit : q.view reg w (n/w) = some a)
    (lt : i < n/w) :
    laneBits w ((m.vec reg).bits%2^n) i = (a.get i).eval b.arg := by
  rw [lane_mod _ (Nat.le_trans (Nat.mul_le_mul_right w lt) (Nat.div_mul_le_self ..))]
  exact v.view hit lt

def packedOp (e : Image) (q : Bank) (vex : Bool) (k d n a b : Nat) (f : FP := .f32) :
    Option (Transition e q (fun m => do
      let x ← m.read (.vec a n)
      let y ← m.read (.vec b n) (!vex)
      let z := Lane.pack f.width (fun i => SSE.arithmetic f k
        (laneBits f.width x i) (laneBits f.width y i)) (n/f.width)
      return .produce ⟨m.raise z.status,← State.index d,vex,n,f,false,0,z.value⟩)) := do
  let w := f.width
  if idx : d < 16 ∧ a < 16 ∧ b < 16 ∧ (n = 128 ∨ n = 256) ∧ 0 < n/w then
    let dest : GP := ⟨d,idx.1⟩
    let l : GP := ⟨a,idx.2.1⟩
    let h : GP := ⟨b,idx.2.2.1⟩
    let x ← (q.view l w (n/w)).attach
    let y ← (q.view h w (n/w)).attach
    let r : Batch := ⟨.arithmetic k,f,w,n/w,x.val.get,y.val.get⟩
    if ok : q.ready = true ∧ r.ready q.fresh = true then
      return ⟨(q.emit r).put dest w (n/w) (names q.fresh w),Nat.le_add_right ..,by
        intro world j m _ _ v
        let lane := fun i => SSE.arithmetic f k (laneBits w ((m.vec l).bits%2^n) i)
          (laneBits w ((m.vec h).bits%2^n) i)
        let z := Lane.pack w lane (n/w)
        let p : Production := ⟨m.raise z.status,dest,vex,n,f,false,0,z.value⟩
        refine ⟨.produce p,?_,?_⟩
        · delta Machine.read
          simp only [State.index,dite_eq_left idx.1,dite_eq_left idx.2.1,
            dite_eq_left idx.2.2.1,bind,pure,Except.bind,Except.pure]; rfl
        rintro t ⟨bits,reply,rfl⟩
        have good : r.Good world.arg (laneBits w bits) := by
          intro i hi
          have choice := reply.2 i hi
          change Produced f (laneBits w (z.value%2^n) i) (laneBits w bits i) at choice
          rw [lane_mod _ (Nat.le_trans (Nat.mul_le_mul_right w hi) (Nat.div_mul_le_self ..)),
            packed _ _ hi] at choice
          simp only [lane,arithmetic_value,vec_get v x.property hi,vec_get v y.property hi] at choice
          rw [Nat.mod_eq_of_lt (show f.binary k (x.val.get i |>.eval world.arg)
            (y.val.get i |>.eval world.arg) < 2^w from FP.binary_lt ..)] at choice
          exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),choice⟩
        refine ⟨_,oldWords world.arg q.fresh (laneBits w bits),?_⟩
        apply ((v.emit ok.1 ok.2 good).raise z.status).put dest vex n bits
          (by unfold w; cases f <;> decide) idx.2.2.2.2
        intro i hi
        rw [wrote _ _ _ idx.2.2.2.1 (Nat.le_trans (Nat.mul_le_mul_right w hi) (Nat.div_mul_le_self ..))]
        exact (newWord world.arg q.fresh (laneBits w bits) (good i hi).1).symm⟩
    else none
  else none

end Oath.X64.LLVM.Calls
