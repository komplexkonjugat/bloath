import Oath.Source.Control.Validate

namespace Oath.Source.Control
open Scalar (Value TypeOf Inputs Store Facts Holds Parameter)
open BIR.Generic (Code Site Values Datum Binding bindArgs projectField fetch Instruction)
set_option backward.match.sparseCases false

def Fits (x : Inputs) (s : Store) (vs : Values) :=
  ∀ {j v}, s.get j = some v → vs j = some (.word (v.eval x))

def frame (s : Store) (vs : Values) : BIR.Frame Datum := ⟨s.block,s.pc,vs⟩

theorem Fits.write (h : Fits x s vs) (j v kill) :
    Fits x (s.write j v kill) ((frame s vs).write j (.word (v.eval x)) kill).get := by
  intro i a read
  simp only [frame,BIR.Frame.write] at read ⊢
  by_cases dst : i = j
  · rw [ite_eq_left dst] at read ⊢
    cases read; rfl
  rw [ite_eq_right dst] at read ⊢
  split at read
  · contradiction
  · next ne => rw [ite_eq_right ne]; exact h read

theorem Fits.jump (h : Fits x s vs) (j) : Fits x (s.goto j) vs := h

theorem Fits.resume {cell : Nat} {ty : TypeOf} (h : Fits x s vs) (dst : Nat)
    (small : r < 2^ty.width) :
    Fits (put x cell r) (resume s dst cell ty) ((frame s vs).write (.reg dst) (.word r)).get := by
  intro i a read
  simp only [Control.resume,frame,BIR.Frame.write,reduceCtorEq,ite_false] at read ⊢
  by_cases dstEq : i = .reg dst
  · rw [ite_eq_left dstEq] at read ⊢
    cases read
    simp only [Value.eval,put,ite_true,Nat.mod_eq_of_lt small]
  · rw [ite_eq_right dstEq] at read ⊢
    obtain ⟨get,free⟩ := Option.filter_eq_some_iff.mp read
    rw [preserved free]
    exact h get

theorem Fits.transfer (h : Fits x s vs) (ok : aligned s args ps = true) (b : Nat) :
    Fits (substitute x args) ⟨b,0,seed ps⟩ vs := by
  intro j v read
  change seed ps j = some v at read
  induction ps with
  | nil => contradiction
  | cons a rest ih =>
    simp only [aligned,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨first,tail⟩ := ok
    rw [seed] at read
    split at read
    · next eq =>
      subst j; cases read
      obtain ⟨u,lookup,pass⟩ := (Option.any_eq_true ..).mp first
      obtain ⟨ty,live⟩ := of_decide_eq_true pass
      have small := u.bound x
      rw [ty] at small
      simp only [Value.eval,substitute,lookup,Nat.mod_eq_of_lt small]
      exact h live
    · exact ih tail read

-- The nth input goes to slot n. The lower slots must still be empty
-- when adding a binding to the recursively constructed argument frame.
private theorem bind_aux {st : BIR.Generic.State} (h : Fits x s st.frame.get)
    (ok : agrees s base ps args bs = true) :
    ∃ vs, bindArgs st bs = some vs ∧ (∀ i, i < base → vs (.slot i) = none) ∧
      ∀ j p, byIndex ps j = some p →
        vs (.slot (base+j)) = some (.word (actuals x args j % 2^p.ty.width)) := by
  induction ps generalizing base args bs with
  | nil =>
    cases args <;> cases bs <;> try contradiction
    exact ⟨_,rfl,fun _ _ => rfl,fun j _ get => by cases j <;> contradiction⟩
  | cons p ps ih =>
    cases args with
    | nil => cases bs <;> contradiction
    | cons v args =>
      cases bs with
      | nil => contradiction
      | cons a bs =>
        obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨path,slot,kind,ty,get⟩ := of_decide_eq_true first
        obtain ⟨vs,bound,empty,live⟩ := ih rest
        have small := v.bound x
        rw [ty] at small
        have load : projectField st a.src a.path = some (.word (v.eval x)) := by
          rw [projectField,path,h get]; rfl
        refine ⟨(fun j => if j = .slot base then some (.word (v.eval x)) else vs j),?_,?_,?_⟩
        · have valid : a.type.accepts (.word (v.eval x)) = true := by
            rw [kind]
            exact decide_eq_true small
          simp [bindArgs,load,slot,valid,guard,bound,empty base (Nat.lt_succ_self _)]
        · intro i lt
          dsimp only
          rw [ite_eq_right (fun eq => Nat.ne_of_lt lt (BIR.Loc.slot.inj eq))]
          exact empty i (Nat.lt_succ_of_lt lt)
        · intro j q find
          cases j with
          | zero =>
            cases find
            simp [actuals,byIndex,Nat.mod_eq_of_lt small]
          | succ j =>
            dsimp only
            have ne : BIR.Loc.slot (base+j.succ) ≠ .slot base :=
              fun eq => Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos j)) (BIR.Loc.slot.inj eq)
            rw [ite_eq_right ne,Nat.add_succ,← Nat.succ_add]
            exact live j q find

theorem bind_sound {st : BIR.Generic.State} (h : Fits x s st.frame.get)
    (ok : agrees s 0 ps args bs = true) :
    ∃ vs, bindArgs st bs = some vs ∧ Fits (actuals x args) (initial ps) vs := by
  obtain ⟨vs,bound,_,live⟩ := bind_aux h ok
  refine ⟨vs,bound,?_⟩
  intro j v get
  cases j with
  | reg => contradiction
  | slot i =>
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp get
    specialize live i p hp
    rw [Nat.zero_add] at live
    exact live

def Admitted (q : Context) (d : Definition) :=
  q.db.lookup d.fn = some d.f ∧ q.layouts.lookup d.fn = some d.info

def Checked (q : Context) (d : Definition) (hs : Heads) (s : Store) (facts : Facts) (t : Flow) :=
  ∃ n forks, walk q d n forks hs s facts t = true

theorem entry_checked (ok : validates q = true) (a : Admitted q d) :
    Checked q d [] (initial d.f.params) [] d.f.body := by
  have mem : (d.fn,d.f) ∈ q.db := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp a.1
    rw [eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have start : verifies q d.fn d.f = true := List.all_eq_true.mp ok _ mem
  simp only [verifies,a.2,Option.any_some] at start
  exact ⟨_,_,start⟩

-- A back edge needs no recursive validation: it restores exactly an
-- already checked header under a fresh instantiation of its cells.
inductive Bound (q : Context) (d : Definition) : Heads → Prop where
  | nil : Bound q d []
  | cons {h hs} : Bound q d hs →
      Checked q d (h::hs) (headerStore h) [] h.body → Bound q d (h::hs)

theorem Bound.reenter (b : Bound q d hs) (ok : findHead j hs = some (h,rest)) :
    Bound q d (h::rest) ∧ Checked q d (h::rest) (headerStore h) [] h.body := by
  induction b with
  | nil => contradiction
  | cons tail head ih =>
    rw [findHead] at ok
    split at ok
    · cases ok; exact ⟨.cons tail head,head⟩
    · exact ih ok

abbrev Saved := List (BIR.Saved Datum)

-- The result type connects the running callee to the waiting caller.
-- Save the actual call instruction for requires blame, and the proof
-- of the remainder of this caller, including every enclosing loop.
inductive Stack (q : Context) : TypeOf → List Caller → Saved → Prop where
  | nil : Stack q ty [] []
  | push {d : Definition} {hs s vs x facts cs ss ty o dst t i} :
      Admitted q d → Bound q d hs → Fits x s vs → Holds x facts →
      Stack q d.f.result cs ss →
      fetch q.code (d.site s) = some i → i.origin = some o →
      Checked q d hs (resume s dst (resultCell d.f.params.length o) ty)
        (keep (resultCell d.f.params.length o) facts) t →
      Stack q ty (⟨d.fn,o,x,loops hs,t⟩::cs) (⟨d.id,frame s vs,dst⟩::ss)

end Oath.Source.Control
