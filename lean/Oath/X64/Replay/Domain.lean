import Oath.X64.Replay.Paths

namespace Oath.X64.Replay
open Oath.BIR.Opt.Release (Arg Export Param)
open Oath.Source (byIndex)
set_option backward.match.sparseCases false
variable {id : Nat}

def params : List Nat → Nat → List (Nat × Param)
  | [],_ => []
  | w::ws,k => (k,.word w) :: params ws (k+1)

def actual (x : Words) : List Nat → Nat → List Arg
  | [],_ => []
  | w::ws,k => .word (x k % 2^w) :: actual x ws (k+1)

def slotsFor (x : Words) (ws : List Nat) (k : Nat) :=
  ((params ws k).map Prod.fst).zip (actual x ws k)

private theorem lookup (x : Words) (ws : List Nat) (k i : Nat) :
    (slotsFor x ws k).lookup (k+i) =
      (byIndex ws i).map fun w => Arg.word (x (k+i) % 2^w) := by
  induction ws generalizing k i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero =>
      change (List.cons (k,Arg.word (x k % 2^w)) (slotsFor x ws (k+1))).lookup k = _
      rw [List.lookup,show (k == k) = true from Nat.beq_refl k]
      rfl
    | succ i =>
      have ne : k+i.succ ≠ k := Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      change (List.cons (k,Arg.word (x k % 2^w)) (slotsFor x ws (k+1))).lookup _ = _
      have skip : (k+i.succ == k) = false := Bool.eq_false_iff.mpr fun h => ne (Nat.eq_of_beq_eq_true h)
      rw [List.lookup,skip,show k+i.succ = k+1+i by
        rw [Nat.add_assoc,Nat.add_comm 1 i]]
      exact ih (k+1) i

def Covers (e : Export) (id : Nat) (ws : List Nat) :=
  ∀ x, e.valid .linux (actual x ws 0) = true ∧
    e.start (actual x ws 0) .frozen = start id ws x

theorem covers {e : Export} (entry : e.id = root) (abi : e.params = params ws 0) :
    Covers e root ws := by
  intro x
  have valid (k : Nat) : (actual x ws k).length = (params ws k).length ∧
      ((params ws k).zip (actual x ws k)).all
        (fun (p,a) => BIR.Opt.Release.accepts .linux p.2 a) = true := by
    clear abi
    induction ws generalizing k with
    | nil => exact ⟨rfl,rfl⟩
    | cons w ws ih =>
      obtain ⟨len,tail⟩ := ih (k+1)
      exact ⟨congrArg Nat.succ len,Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos w)),tail⟩⟩
  constructor
  · rw [Export.valid,abi]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (valid 0).1,(valid 0).2⟩
  rw [Export.start,abi,entry,start]
  dsimp only
  congr 4
  funext l
  cases l with
  | reg => rfl
  | slot i =>
    have h := lookup x ws 0 i
    rw [Nat.zero_add] at h
    change ((slotsFor x ws 0).lookup i).map Arg.datum = _
    rw [h,values]
    cases byIndex ws i <;> rfl

def Signature (m : BIR.Generic.V31.Module) (name : Octets) (id : Nat) (ws : List Nat) :=
  BIR.Opt.Release.exportAt m (m.entry,name.map UInt8.toNat) =
    some ⟨id,name.map UInt8.toNat,params ws 0⟩

private theorem actual_args (ρ : LLVM.Inputs) (xs : List Structural.Numeric.Input)
    (eq : xs.map LLVM.param = params ws i) : LLVM.args ρ xs = actual ρ.word ws i := by
  induction ws generalizing xs i with
  | nil => cases xs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons h t =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨s,u⟩ := Prod.mk.inj head
      cases u
      cases s
      exact congrArg (List.cons _) (ih t tail)

theorem scalar_entry {m : BIR.Generic.V31.Module} {a : LLVM.ABI}
    (sig : Signature m name id ws)
    (abi : BIR.Opt.Release.exportAt m (m.entry,name.map UInt8.toNat) = some (LLVM.entry m.entry name a))
    (ρ : LLVM.Inputs) :
    (LLVM.entry m.entry name a).start (LLVM.args ρ a.inputs) .frozen = start id ws ρ.word := by
  have eq := Option.some.inj (abi.symm.trans sig)
  have ps := congrArg Export.params eq
  rw [actual_args ρ a.inputs (ws := ws) (i := 0) ps]
  exact (covers (congrArg Export.id eq) (ws := ws) ps ρ.word).2

def loopWords (ρ : LLVM.Inputs) : Words := fun i => ρ.word (i+2)

private theorem loop_args (ρ : LLVM.Inputs) (xs : List (Nat × Nat))
    (eq : LLVM.Loops.params xs = params ws i) :
    LLVM.Loops.scalars xs ρ = actual (loopWords ρ) ws i := by
  induction ws generalizing xs i with
  | nil => cases xs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons h t =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨s,u⟩ := Prod.mk.inj head
      cases u
      cases s
      exact congrArg (List.cons _) (ih t tail)

theorem loop_entry {c : LLVM.Loops.Certificate}
    (sig : Signature c.source name id ws)
    (abi : BIR.Opt.Release.exportAt c.source (c.source.entry,name.map UInt8.toNat) =
      some (c.interface.exported c.source.entry name)) (b xs) :
    c.interface.view = none ∧ c.entry name b xs .frozen = start id ws (loopWords b.arg) := by
  have eq := Option.some.inj (abi.symm.trans sig)
  have ps := congrArg Export.params eq
  have cov := covers (congrArg Export.id eq) (ws := ws) ps
  simp only [LLVM.Loops.Interface.exported] at ps
  cases view : c.interface.view with
  | some i =>
    rw [view] at ps
    cases ws <;> cases ps
  | none =>
    refine ⟨rfl,?_⟩
    rw [view] at ps
    unfold LLVM.Loops.Certificate.entry LLVM.Loops.Interface.args
    rw [view]
    exact (loop_args b.arg c.interface.words (ws := ws) (i := 0) ps).symm ▸ (cov (loopWords b.arg)).2

end Oath.X64.Replay
