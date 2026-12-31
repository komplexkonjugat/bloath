import Oath.X64.LLVM.Moves

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value location vectorIndex)
open BIR.Generic (FP)
set_option backward.match.sparseCases false
variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

def Scalar : Plan → Prop
  | .exact _ => True
  | .produce p => p.scalar = true

def commit (reply : Nat) : Plan → Machine
  | .exact u => u
  | .produce p => p.commit (choose p.format p.usual reply)

def serial (n : Nat) : Plan → Nat
  | .exact _ => n
  | .produce _ => n+1

def Plans (b : World) (c : Option Continuation) (n : Nat) (u : File) (e : Effect Plan) :=
  ∃ p, e = .ok p ∧ Scalar p ∧ Rel b c (serial n p) u (commit (b.arg.reply n) p)

theorem vecIndex (ok : vectorIndex d = some i) : ∃ w, d = .vec i.val w := by
  cases d <;> try contradiction
  unfold vectorIndex at ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,rfl⟩

theorem read_vec (m : Machine) (i : GP) (w : Nat) :
    m.read (.vec i.val w) = .ok ((m.vec i).bits%2^w) := by
  unfold Machine.read
  simp only [State.index,dite_eq_left i.isLt,Fin.eta,bind,pure,Except.bind,Except.pure]

theorem vec_low (y : Ymm) (le : w ≤ k) (small : w ≤ 128) :
    (y.bits%2^k)%2^w = y.low.val%2^w := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le),
    ← Nat.mod_mod_of_dvd y.bits (Nat.pow_dvd_pow _ small),Ymm.bits,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt y.low.isLt]

theorem low_word (den : Holds b v a) (ok : a.narrow w = some (.word x)) :
    v%2^w = x.eval b.arg := by
  cases a <;> unfold Value.narrow at ok <;> dsimp only at ok
  case word =>
    cases ok
    rw [Expr.lower,show v = _ from (den : v = _)]
  case input =>
    split at ok <;> try contradiction
    rename_i le
    cases ok
    rw [Expr.lower,← show _ = _ from (den : _ = _),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]
  all_goals split at ok <;> cases ok

theorem Rel.readFP (r : Rel b c n f m) (small : w ≤ 64) (ok : f.readFP w a = some x) :
    ∃ v, m.read a = .ok v ∧ Lane.copy w v = x.eval b.arg := by
  obtain ⟨_,guarded,read⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at guarded
  split at guarded <;> try contradiction
  rename_i valid
  cases a with
  | vec i k =>
    obtain ⟨v,h,eq⟩ := Option.bind_eq_some_iff.mp read
    cases v <;> try contradiction
    cases eq
    unfold File.read at h
    simp only [guard] at h
    split at h <;> try contradiction
    rename_i idx
    obtain ⟨_,_,narrow⟩ := Option.bind_eq_some_iff.mp h
    let j : GP := ⟨i,idx.1⟩
    exact ⟨_,read_vec m j k,(vec_low _ (of_decide_eq_true valid)
      (Nat.le_trans small (by decide))).trans (low_word (r.vec j) narrow)⟩
  | reg | mem =>
    unfold Target.vectorWidth at valid
    simp only [Bool.and_eq_true,Nat.beq_eq_true_eq] at valid
    obtain ⟨loc,size⟩ := valid
    obtain ⟨hit,lt⟩ := r.num loc read
    rw [size] at lt
    subst w
    rw [Operand.width] at small
    refine ⟨_,?_,Lane.bitcast lt⟩
    first | exact hit | unfold Machine.read; dsimp only; rw [ite_eq_left small]; exact hit
  | _ => contradiction

theorem Rel.lane (r : Rel b c n f m) (i : GP) (vex : Bool) (k y : Nat)
    (den : ((m.put i vex k y).vec i).low.val%2^w = x.eval b.arg) :
    Rel b c n (f.setLane i w x) (m.put i vex k y) := by
  refine {r with vec := ?_}
  intro j
  by_cases eq : i = j
  · subst j
    simp only [File.setLane,Nat.beq_eq_true_eq,ite_true]
    exact den
  · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
    simp only [File.setLane,Nat.beq_eq_true_eq,ne,ite_false,Machine.put_other _ eq]
    exact r.vec j

def storeLane (m : Machine) (vex : Bool) (d : Operand) (y : Nat) : Effect Plan := do
  return .exact (← m.write vex d y)

theorem Rel.storeLane (r : Rel b c n f m) (small : w ≤ 64)
    (hit : f.lane d w x = some u) (den : y%2^w = x.eval b.arg) :
    Plans b c n u (storeLane m vex d y) := by
  cases d with
  | vec i k =>
    obtain ⟨j,idx,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨_,id⟩ := vecIndex idx
    cases id
    have lane : ((m.put j vex k y).vec j).low.val%2^w = x.eval b.arg := by
      rw [Machine.put_same]
      exact (Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow _ (Nat.le_trans small
        (by decide : 64 ≤ 128)))).trans den
    refine ⟨.exact (m.put j vex k y),?_,trivial,r.lane j vex k y lane⟩
    unfold Arch.storeLane Machine.write
    simp only [State.index,dite_eq_left j.isLt,Fin.eta,bind,pure,Except.bind,Except.pure]
  | reg | mem =>
    unfold File.lane at hit
    simp only [guard] at hit
    split at hit <;> try contradiction
    rename_i width
    obtain ⟨_,_,put⟩ := Option.bind_eq_some_iff.mp hit
    subst w
    rw [Operand.width] at small
    obtain ⟨s,write,ok⟩ := r.write put den
    refine ⟨.exact {m with core := s},?_,trivial,ok⟩
    unfold Arch.storeLane Machine.write
    dsimp only
    first | rw [ite_eq_left small,write] | rw [write]
    rfl
  | _ =>
    unfold File.lane at hit
    simp only [guard] at hit
    split at hit <;> contradiction

def transport (m : Machine) (vex : Bool) (w : Nat) (d a : Operand) : Effect Plan := do
  storeLane m vex d (Lane.copy w (← m.read a))

theorem Rel.transport (r : Rel b c n f m) (small : w ≤ 64)
    (hit : f.transport w d a = some u) : Plans b c n u (transport m vex w d a) := by
  obtain ⟨x,read,put⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,got,den⟩ := r.readFP small read
  rw [Arch.transport,got]
  exact r.storeLane small put (y := Lane.copy w v) ((Nat.mod_mod ..).trans den)

def moveScalar (m : Machine) (vex : Bool) (w : Nat) (d a z : Operand) : Effect Plan := do
  let lo := Lane.copy w (← m.read z)
  if d matches .mem .. then return ← storeLane m vex d lo
  let keep ← if z matches .mem .. then pure 0 else m.read a
  storeLane m vex d (Ymm.merge w keep lo)

theorem Rel.moveScalar (r : Rel b c n f m) (small : w ≤ 64)
    (hit : f.moveScalar w d a z = some u) : Plans b c n u (moveScalar m vex w d a z) := by
  cases d with
  | mem => exact r.transport small hit
  | vec i k =>
    have keep : ∃ p, (if z matches .mem .. then pure 0 else m.read a) = .ok p ∧
        f.transport w (.vec i k) z = some u := by
      cases z <;> unfold File.moveScalar at hit <;> dsimp only at hit
      case mem => exact ⟨0,rfl,hit⟩
      all_goals
        obtain ⟨j,idx,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨_,rfl⟩ := vecIndex idx
        exact ⟨_,read_vec ..,rest⟩
    obtain ⟨p,h,trans⟩ := keep
    obtain ⟨x,read,put⟩ := Option.bind_eq_some_iff.mp trans
    obtain ⟨v,got,den⟩ := r.readFP small read
    have eq : Arch.moveScalar m vex w (.vec i k) a z =
        Arch.storeLane m vex (.vec i k) (Ymm.merge w p (Lane.copy w v)) := by
      cases z <;> simp only [Arch.moveScalar,got,bind,Except.bind,ite_true,Bool.false_eq_true,
        ite_false] <;> first | cases h; rfl | rw [show m.read a = _ from h]
    rw [eq]
    exact r.storeLane small put (y := Ymm.merge w p (Lane.copy w v)) (by
      rw [Ymm.merge,Nat.add_mul_mod_self_left,Nat.mod_mod,Lane.copy,Nat.mod_mod]; exact den)
  | _ => contradiction

end Oath.X64.LLVM.Arch
