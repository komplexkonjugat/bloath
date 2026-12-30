import Oath.X64.LLVM.Calls.Shuffle

namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic (FP)
open Arch
open Oath.X64.LLVM.Target (Image)
set_option backward.match.sparseCases false

theorem extreme_lt (f : FP) (b : Bool) (x : a < 2^f.width) (y : c < 2^f.width) :
    GroundVector.extremum f b a c < 2^f.width := by
  rw [← extreme]
  split <;> assumption

def extrema (e : Image) (q : Bank) (f : FP) (vex maximum : Bool) (d n a b : Nat) :
    Option (Transition e q (fun m => do
      let x ← m.read (.vec a n)
      let y ← m.read (.vec b n) (!vex)
      let z := Lane.pack f.width (fun i =>
        SSE.minmax f maximum (laneBits f.width x i) (laneBits f.width y i)) (n/f.width)
      return .exact (← (m.raise z.status).write vex (.vec d n) z.value))) := do
  let w := f.width
  if idx : d < 16 ∧ a < 16 ∧ b < 16 ∧ (n = 128 ∨ n = 256) ∧ 0 < n/w then
    let dest : GP := ⟨d,idx.1⟩
    let l : GP := ⟨a,idx.2.1⟩
    let h : GP := ⟨b,idx.2.2.1⟩
    let x ← (q.view l w (n/w)).attach
    let y ← (q.view h w (n/w)).attach
    let r : Batch := ⟨.extreme maximum,f,w,n/w,x.val.get,y.val.get⟩
    if ok : q.ready = true ∧ r.ready q.fresh = true then
      return ⟨(q.emit r).put dest w (n/w) (names q.fresh w),Nat.le_add_right ..,by
        intro world j m _ _ v
        let lane := fun i => SSE.minmax f maximum (laneBits w ((m.vec l).bits%2^n) i)
          (laneBits w ((m.vec h).bits%2^n) i)
        let z := Lane.pack w lane (n/w)
        let out := (m.raise z.status).put dest vex n z.value
        refine ⟨.exact out,?_,?_⟩
        · delta Machine.read Machine.write
          simp only [State.index,dite_eq_left idx.1,dite_eq_left idx.2.1,
            dite_eq_left idx.2.2.1,bind,pure,Except.bind,Except.pure]; rfl
        rintro t (eq : t = out)
        subst t
        let vals := fun i => (lane i).value
        have good : r.Good world.arg vals := by
          intro i hi
          refine ⟨extreme_lt f maximum (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
          simp only [vals,lane,SSE.minmax,vec_get v x.property hi,vec_get v y.property hi]; rfl
        refine ⟨_,oldWords world.arg q.fresh vals,?_⟩
        apply ((v.emit ok.1 ok.2 good).raise z.status).put dest vex n z.value
          (by unfold w; cases f <;> decide) idx.2.2.2.2
        intro i hi
        rw [wrote _ _ _ idx.2.2.2.1 (Nat.le_trans (Nat.mul_le_mul_right w hi) (Nat.div_mul_le_self ..)),
          packed _ _ hi]
        exact (Nat.mod_eq_of_lt (good i hi).1).trans
          (newWord world.arg q.fresh vals (good i hi).1).symm⟩
    else none
  else none

def doubleOp (g : Fields) : Act := fun m => do
  let h := g.head
  let keep ← m.read (.vec (if h.vex then h.v else g.regIndex) 128)
  let y ← m.read (g.vrm 64)
  let z := SSE.minmax .f64 (h.op == 0x5f) (Lane.copy 64 keep) (Lane.copy 64 y)
  return .exact (← (m.raise z.status).write h.vex (g.vec 128) (Ymm.merge 64 keep z.value))

def double (e : Image) (q : Bank) (g : Fields) : Option (Transition e q (doubleOp g)) := do
  let h := g.head
  let maximum := h.op == 0x5f
  let a := Operand.vec (if h.vex then h.v else g.regIndex) 128
  let x ← (q.file.readFP 64 a).attach
  let y ← (q.file.readFP 64 (g.vrm 64)).attach
  let r := single (.extreme maximum 0) .f64 64 x.val y.val
  if ok : g.regIndex < 16 ∧ q.ready = true ∧ r.ready q.fresh = true then
    let d : GP := ⟨g.regIndex,ok.1⟩
    return ⟨(q.emit r).put d 64 1 (names q.fresh 64),Nat.le_add_right ..,by
      intro world j m _ _ v
      obtain ⟨keep,kl,left⟩ := v.rel.readFP (by decide : 64 ≤ 64) x.property
      obtain ⟨raw,kr,right⟩ := v.rel.readFP (by decide : 64 ≤ 64) y.property
      let z := SSE.minmax .f64 maximum (Lane.copy 64 keep) (Lane.copy 64 raw)
      let out := (m.raise z.status).put d h.vex 128 (Ymm.merge 64 keep z.value)
      refine ⟨.exact out,?_,?_⟩
      · unfold a h at kl
        delta doubleOp Machine.write
        simp only [kl,kr,Fields.vec,State.index,dite_eq_left ok.1,bind,pure,
          Except.bind,Except.pure]; rfl
      rintro t (eq : t = out)
      subst t
      have good : r.Good world.arg (fun _ => z.value) := by
        intro i _
        refine ⟨extreme_lt .f64 maximum (Nat.mod_lt _ (Nat.two_pow_pos _))
          (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
        simp only [z,SSE.minmax,left,right]; rfl
      refine ⟨_,oldWords world.arg q.fresh (fun _ => z.value),?_⟩
      apply ((v.emit ok.2.1 ok.2.2 good).raise z.status).put d h.vex 128 _
        (by decide) Nat.zero_lt_one
      intro i hi
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi),lowLane _ (by decide)]
      have val := (Ymm.scalar_parts (m.vec d) h.vex keep z.value (Or.inr rfl : 64 = 32 ∨ 64 = 64)).1
      have lt : z.value < 2^64 := (good 0 Nat.zero_lt_one).1
      exact val.trans ((Nat.mod_eq_of_lt lt).trans
        (newWord world.arg q.fresh (fun _ => z.value) (i := 0) lt).symm)⟩
  else none

def more (e : Image) (q : Bank) : (op : Extra) → Option (Transition e q (fun m => op.exec m))
  | .unary f tag => unaryOp e q f tag
  | .duplicate d n a => duplicate e q d n a
  | .insert d a src k => insert e q d a src k
  | .odd d a => odd e q d a
  | .shuffle d a => shuffle e q d a 32 <|> shuffle e q d a 64
  | .extreme d n a b high => extrema e q .f64 true high d n a b
  | .arithmetic k d n a b => packedOp e q true k d n a b .f64

end Oath.X64.LLVM.Calls
