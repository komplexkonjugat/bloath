import Oath.Source.Aggregate.Validate

namespace Oath.Source.Aggregate
open BIR.Generic (Values Datum World Config fetch point bindArgs projectField)
set_option backward.match.sparseCases false

def Fits (x : Inputs) (s : Store) (vs : Values) :=
  ∀ {i a}, s.get i = some a → vs i = some (a.eval x)

def frame (s : Store) (vs : Values) : BIR.Frame Datum := ⟨s.block,s.pc,vs⟩

theorem Fits.write (h : Fits x s vs) (j a kill) :
    Fits x (s.write j a kill) ((frame s vs).write j (a.eval x) kill).get := by
  intro i v read
  simp only [frame,BIR.Frame.write] at read ⊢
  split at read
  · next e => cases read; rw [ite_eq_left e]
  · next e =>
    rw [ite_eq_right e]
    split at read <;> try contradiction
    next ne => rw [ite_eq_right ne]; exact h read

theorem Fits.jump (h : Fits x s vs) (j) : Fits x (s.goto j) vs := h

theorem Fits.remove (h : Fits x s vs) (j) (v : Option Datum) :
    Fits x (forget s j) (fun i => if i = j then v else vs i) := by
  intro i a read
  simp only [forget] at read
  dsimp only
  split at read <;> try contradiction
  next ne => rw [ite_eq_right ne]; exact h read

theorem Fits.reads {js : List BIR.Loc} {args : List Value} (h : Fits x s vs)
    (ok : js.map s.get = args.map some) :
    js.map vs = (args.map (Value.eval x)).map some := by
  induction js generalizing args with
  | nil => cases args <;> first | rfl | contradiction
  | cons j js ih =>
    cases args <;> try contradiction
    obtain ⟨first,rest⟩ := List.cons.inj ok
    rw [List.map_cons,h first,ih rest]; rfl

theorem Fits.transfer (h : Fits x s vs) (ok : aligned s env cells = true) (b : Nat) :
    Fits (substitute x env) ⟨b,0,seed cells⟩ vs := by
  intro j a read
  change seed cells j = some a at read
  induction cells with
  | nil => contradiction
  | cons i rest ih =>
    simp only [aligned,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    rw [seed] at read
    split at read
    · next eq =>
      subst j; cases read
      obtain ⟨v,lookup,pass⟩ := (Option.any_eq_true ..).mp head
      simp only [Value.eval,substitute,lookup]
      exact h (of_decide_eq_true pass)
    · exact ih tail read

def admitted (args : Args) (x : Inputs) :=
  args.all fun (ty,v) => ty.accepts (v.eval x)

private theorem bind_aux {st : BIR.Generic.State} (h : Fits x s st.frame.get)
    (ok : agrees s base args bs = true) (good : admitted args x = true) :
    ∃ vs, bindArgs st bs = some vs ∧ (∀ i, i < base → vs (.slot i) = none) ∧
      ∀ j p, byIndex args j = some p → vs (.slot (base+j)) = some (p.2.eval x) := by
  induction args generalizing base bs with
  | nil =>
    cases bs <;> try contradiction
    exact ⟨_,rfl,fun _ _ => rfl,fun j _ get => by cases j <;> contradiction⟩
  | cons arg args ih =>
    obtain ⟨ty,v⟩ := arg
    cases bs <;> try contradiction
    rename_i a bs
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨path,slot,kind,get⟩ := of_decide_eq_true first
    simp only [admitted,List.all_cons,Bool.and_eq_true] at good
    obtain ⟨valid,tail⟩ := good
    obtain ⟨vs,bound,empty,live⟩ := ih rest tail
    have load : projectField st a.src a.path = some (v.eval x) := by
      rw [projectField,path,h get]; rfl
    refine ⟨(fun j => if j = .slot base then some (v.eval x) else vs j),?_,?_,?_⟩
    · change ty.accepts (v.eval x) = true at valid
      simp [bindArgs,load,slot,kind,valid,guard,bound,empty base (Nat.lt_succ_self _)]
    · intro i lt
      dsimp only
      rw [ite_eq_right (fun eq => Nat.ne_of_lt lt (BIR.Loc.slot.inj eq))]
      exact empty i (Nat.lt_succ_of_lt lt)
    · intro j q find
      cases j with
      | zero => cases find; simp
      | succ j =>
        dsimp only
        have ne : BIR.Loc.slot (base+j.succ) ≠ .slot base :=
          fun eq => Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos j)) (BIR.Loc.slot.inj eq)
        rw [ite_eq_right ne,Nat.add_succ,← Nat.succ_add]
        exact live j q find

theorem bind_sound {st : BIR.Generic.State} (h : Fits x s st.frame.get)
    (ok : agrees s 0 args bs = true) (good : admitted args x = true) :
    ∃ vs, bindArgs st bs = some vs ∧ Fits x (argStore args) vs := by
  obtain ⟨vs,bound,_,live⟩ := bind_aux h ok good
  refine ⟨vs,bound,?_⟩
  intro j v read
  cases j with
  | reg => contradiction
  | slot i =>
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp read
    specialize live i p hp
    rw [Nat.zero_add] at live
    exact live

abbrev Stack := Control.Saved

inductive Suspended (x : Inputs) : Saved → Stack → Prop where
  | nil : Suspended x [] []
  | push {s vs ss rs} (fn d : Nat) : Fits x s vs → Suspended x ss rs →
      Suspended x (⟨fn,s,d⟩::ss) (⟨fn,frame s vs,d⟩::rs)

def machine (fn : Nat) (s : Store) (vs : Values) (rs : Stack) : BIR.Generic.State :=
  ⟨fn,frame s vs,rs⟩

def config (w : World) (fn : Nat) (s : Store) (vs : Values) (rs : Stack) : Config :=
  (.run (machine fn s vs rs),Control.world w rs)

def Post (q : Context) (w : World) (o : Outcome) (j : Config) :=
  ∃ st e, j = (.stop st e,{w with memory := w.memory.unwind}) ∧
    match o with
    | .returned v => e = .returned v ∧ st.saved = []
    | .trap fn k site => e = .trap k site ∧ st.id = fn ∧
      ∃ i, fetch q.code (point st) = some i ∧ i.origin = site
    | .denied => e = .denied ∧ st.saved = [] ∧ w.mode = .contract

-- Every enclosing header has its own checked body. Rewinding an outer
-- loop discards the inner headers and restores that precise suffix.
inductive Bound (q : Context) : Heads → Prop where
  | nil : Bound q []
  | cons {h hs k} : Bound q hs →
      walk q k h.fn (h::hs) h.store [] h.facts h.body = true → Bound q (h::hs)

theorem Bound.reenter (b : Bound q hs) (ok : findHead j hs = some (h,rest)) :
    rewind j (loops hs) = some ((h.label,h.body)::loops rest) ∧
    Bound q (h::rest) ∧ ∃ k, walk q k h.fn (h::rest) h.store [] h.facts h.body = true := by
  induction b with
  | nil => contradiction
  | @cons a xs k tail head ih =>
    rw [findHead] at ok
    change rewind j ((a.label,a.body)::loops xs) = _ ∧ _
    rw [rewind]
    split at ok
    · next eq => cases ok; rw [ite_eq_left eq]; exact ⟨rfl,.cons tail head,k,head⟩
    · next ne => rw [ite_eq_right ne]; exact ih ok

inductive Related (q : Context) (w : World) : State → Config → Prop where
  | live {k fn hs s ss x vs rs fs t} :
      Bound q hs → Fits x s vs → Suspended x ss rs → Holds x fs →
      walk q k fn hs s ss fs t = true →
      Related q w (.run fn x (loops hs) (ss.map BIR.Saved.id) t) (config w fn s vs rs)
  | done {o j} : Post q w o j → Related q w (.stop o) j

def After (q : Context) (w : World) (b : State) (i : Config) :=
  ∃ j, Control.Segment q.code i j ∧ Related q w b j

theorem After.before (hop : Control.Hop q.code i j) (rest : After q w b j) : After q w b i := by
  obtain ⟨_,seg,r⟩ := rest
  exact ⟨_,.more hop seg,r⟩

def Sound (q : Context) (w : World) (go : Go) :=
  ∀ {fn hs s ss x vs rs fs t b}, Bound q hs → Fits x s vs → Suspended x ss rs → Holds x fs →
    go fn hs s ss fs t = true → Edge w.mode (.run fn x (loops hs) (ss.map BIR.Saved.id) t) b →
    After q w b (config w fn s vs rs)

end Oath.Source.Aggregate
