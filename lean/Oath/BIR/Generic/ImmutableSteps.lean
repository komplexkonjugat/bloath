import Oath.BIR.Generic.ImmutableWalk

/- A call suspends the actual caller, with both operands read before the
   destination changes. Its result has to satisfy the declared width. -/
namespace Oath.BIR.Generic.Immutable
open Recursion (extend)
set_option backward.match.sparseCases false

def operands (x y : Nat) : Values := fun j =>
  if j = .slot 0 then some (.word x) else if j = .slot 1 then some (.word y) else none

def Implements (p : Image) (target : Option Nat) (call : Oracle) :=
  ∀ id, target = some id → ∀ i j n, i < 2^32 → j < 2^32 → i < j →
    call i j = .returned n → ∀ (u : State) (w : World) d e,
      (n < 2^32 → Execution p.code (.run (write u d n),w) e) →
      Execution p.code (.run (enter u d id (operands i j)),{w with memory := w.memory.enter}) e

theorem read_word (h : word u i = some a) : u.frame.get (.reg i) = some (.word a) := by
  obtain ⟨v,read,eq⟩ := Option.bind_eq_some_iff.mp h
  cases v <;> cases eq
  exact read

theorem call_args (left : word u i = some a) (right : word u j = some b)
    (ha : a < 2^32) (hb : b < 2^32) :
    bindArgs u [⟨.reg i,[],0,.leaf (.word 32)⟩,⟨.reg j,[],1,.leaf (.word 32)⟩] =
      some (operands a b) := by
  have first : Input.accepts (.leaf (.word 32)) (.word a) := decide_eq_true ha
  have second : Input.accepts (.leaf (.word 32)) (.word b) := decide_eq_true hb
  simp [bindArgs,projectField,read_word left,read_word right,Datum.readPath,first,second,guard]
  rfl

theorem load_word {xs : List Nat} (ok : represented xs = true) (get : V31.nth xs i = some v) :
    i < xs.length ∧ sliceWord xs i = v ∧ v < 2^32 := by
  obtain ⟨inside,mem⟩ := nth_mem get
  refine ⟨inside,?_,of_decide_eq_true (List.all_eq_true.mp ok _ mem)⟩
  rw [V31.nth,slice_lookup,ite_eq_left inside] at get
  exact Option.some.inj get

theorem access_sound {op : Access} (hit : fetch p.code (point u) = some i)
    (same : op.action = i.action) (ok : effect p.main target f op = some (d,e))
    (h : Loops.Agrees p.main.layout x s f u) (live : Borrowed p.main xs u)
    (calls : Implements p target call) (value : e.eval xs call x s = some n)
    (tail : n < 2^e.ty.bits → Execution p.code (.run (write u d n),w) exit) :
    Execution p.code (.run u,w) exit := by
  cases op with
  | length d slot =>
    rw [effect] at ok
    split at ok
    · next sig =>
      cases ok
      cases value
      obtain ⟨get,_,size,extent⟩ := live slot none sig
      apply Execution.prepend hit w _ (tail size)
      simp only [execute,← same,Access.action,slice_view get extent size]
    · contradiction
  | trunc d r =>
    obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    cases value
    obtain ⟨small,src⟩ := h.num read
    have raw : operand u 64 r = some (a.eval x s) := operand_iff.mpr ⟨src,small⟩
    apply Execution.prepend hit w _ (tail (Nat.mod_lt _ (by decide)))
    have trunc := Integer.truncate (src := ⟨64,false⟩) (dst := ⟨32,false⟩)
      (a := a.eval x s) (by decide) small
    simp only [execute,← same,Access.action,raw,trunc]
    rfl
  | read d slot r extent b =>
    rw [effect] at ok
    split at ok
    · next sig =>
      obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      simp only [Effect.eval] at value
      split at value
      · next perm =>
        obtain ⟨get,words,size,shape⟩ := live slot extent sig
        obtain ⟨bound,index⟩ := h.num read
        have raw : operand u 64 r = some (a.eval x s) := operand_iff.mpr ⟨index,bound⟩
        obtain ⟨inside,eq,small⟩ := load_word words value
        apply Execution.prepend hit w _ (tail small)
        have fits : sliceWord (xs slot) (a.eval x s) < 2^32 := eq.symm ▸ small
        have step := load_step (slice_view get shape size w.memory) raw
          (fun _ => fits) d i.origin b
        simp only [execute,← same,Access.action,step,accessResult,indexCase,perm,ite_true,inside,eq]
      · contradiction
    · contradiction
  | call d id i' j raw =>
    rw [effect] at ok
    split at ok
    · next targetEq =>
      obtain ⟨a,left,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨b,right,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      simp only [Effect.eval] at value
      split at value
      · next valid =>
        cases ret : call (a.eval x s) (b.eval x s) with
        | returned result =>
          rw [ret] at value
          cases value
          have args := call_args (h.num left).2 (h.num right).2 valid.1 valid.2.1
          apply Execution.prepend hit w _
            (calls id targetEq _ _ _ valid.1 valid.2.1 valid.2.2 ret u w d exit tail)
          simp only [execute,← same,Access.action,args]
        | fault | denied => rw [ret] at value; contradiction
      · contradiction
    · contradiction

end Oath.BIR.Generic.Immutable
