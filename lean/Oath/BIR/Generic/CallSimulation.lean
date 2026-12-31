import Oath.BIR.Generic.CallWalk

/- The result of a successful activation is passed to the suspended
   caller at its saved destination. A recursive hypothesis must work for
   *every* caller, suffix, memory and final exit. Exhaustion and a fault
   supply no continuation. -/
namespace Oath.BIR.Generic.Recursion
open Scalar
set_option backward.match.sparseCases false

def After (p : Code) (w : World) (tail : Tail) (ty : Ty) (e : Exit) : Reply → Prop
  | .ok a b =>
    match tail with
    | [] => e = .returned (value ty a b)
    | f::rest => Fits ty a b → Execution p (.run (f.resume rest (value ty a b)),
        {w with memory := w.memory.leave}) e
  | .denied => tail = [] ∧ e = .denied
  | .fault => False

def Returns (p : Code) (mode : Mode) (cut : Option Cut) (more : Nat → Reply) :=
  ∀ c, cut = some c → ∀ n, n < 2^c.param.bits → ∀ a b, more n = .ok a b →
    ∀ (f : Saved Datum) rest (w : World) e, w.mode = mode →
      (Fits c.result a b → Execution p (.run (f.resume rest (value c.result a b)),w) e) →
      Execution p (.run ⟨c.target,⟨0,0,singleton c.slot (.word n)⟩,f::rest⟩,
        {w with memory := w.memory.enter}) e

theorem initial_valid (small : InBounds (l.params.map Prod.snd) x) :
    Valid x (initial l) ∧ realize x [] (initial l) = state l x (Scalar.initial l) := by
  constructor
  · refine ⟨?_,fun _ mem => nomatch mem⟩
    intro j v read
    obtain ⟨r,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Scalar.initial_valid small _ _ get
  · simp only [realize,initial,mapFrame,state,Option.map_map,List.map_nil,List.nil_append]
    rfl

theorem formal_valid (c : Cut) (small : n < 2^c.param.bits) (tail : Tail) :
    Valid (fun _ => n) (formal c) ∧
    realize (fun _ => n) tail (formal c) =
      ⟨c.target,⟨0,0,singleton c.slot (.word n)⟩,tail⟩ := by
  constructor
  · refine ⟨?_,fun _ mem => nomatch mem⟩
    intro j v get
    simp only [formal,singleton] at get
    split at get
    · cases get; exact small
    · contradiction
  · simp only [realize,formal,mapFrame,singleton,List.map_nil,List.nil_append]
    congr 2
    funext j
    unfold singleton
    split <;> rfl

theorem actual_sound (h : Valid x s) (ok : actual c s args = some a) (tail : Tail) :
    a.eval x < 2^c.param.bits ∧
      bindArgs (realize x tail s) args = some (singleton c.slot (.word (a.eval x))) := by
  cases args with
  | nil => contradiction
  | cons arg rest =>
    cases rest with
    | cons => contradiction
    | nil =>
      rw [actual] at ok
      split at ok
      case isFalse => contradiction
      rename_i sig
      have get := num_read ok
      have small : a.eval x < 2^c.param.bits := h.frame _ _ get
      have accept : arg.type.accepts (Datum.word (a.eval x)) = true := by
        rw [sig.2.2]; exact decide_eq_true (Legacy.profile small).1
      refine ⟨small,?_⟩
      rw [bindArgs,projectField,read get,sig.2.1,sig.1]
      simp only [Option.bind_eq_bind,Option.bind_some,Datum.readPath,Item.datum,
        Register.eval,accept,guard,ite_true,bindArgs,Option.isNone_none,Option.pure_def]
      rfl

theorem pushed {get : Cells} (h : Valid x s) (live : Live x get) (d g : Nat) :
    Valid x (pushFrame s d g get) := by
  refine ⟨live,?_⟩
  intro f mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact h.frame
  · exact h.saved _ old

theorem resumed (h : Valid x s) (saved : s.saved = f::rest) (hv : v.Valid x) (tail : Tail) :
    Valid x (f.resume rest v) ∧ realize x tail (f.resume rest v) =
      (mapSaved (Item.datum x) f).resume (rest.map (mapSaved (Item.datum x)) ++ tail) (v.datum x) := by
  constructor
  · refine ⟨(h.saved f (by rw [saved]; exact .head _)).write hv _ _,?_⟩
    intro g mem
    exact h.saved g (by rw [saved]; exact .tail _ mem)
  · simp only [realize,Saved.resume,mapSaved,map_write]

theorem output_sound (h : v.Valid x) (ok : output ty v = some u) :
    Fits ty (u.1.eval x) (u.2.eval x) ∧ v.datum x = value ty (u.1.eval x) (u.2.eval x) := by
  cases v with
  | scalar r =>
    cases r with
    | bit => contradiction
    | num t a =>
      rw [output] at ok
      split at ok
      · next good =>
        cases ok
        obtain ⟨rfl,ne⟩ := good
        simp only [Fits,value,isPair,decide_eq_false ne,Bool.false_eq_true,ite_false]
        exact ⟨h,rfl⟩
      · contradiction
  | pair a b =>
    rw [output] at ok
    split at ok
    · cases ok; subst ty; exact ⟨h,rfl⟩
    · contradiction

theorem returned_sound (h : v.Valid x) (ok : returned ty v = some u) :
    Fits ty (u.first.eval x) (u.second.eval x) ∧
      v.datum x = value ty (u.first.eval x) (u.second.eval x) := by
  unfold returned at ok
  split at ok
  · subst ty
    cases v with
    | pair => contradiction
    | scalar r =>
      cases r with
      | num => contradiction
      | bit b =>
        cases ok
        refine ⟨?_,rfl⟩
        change (b.eval x).toNat < 2^1
        cases b.eval x <;> decide
  · obtain ⟨⟨a,b⟩,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact output_sound h read

theorem check_pass {pair : Bool} (ok : After p w tail ty e (observe mode pair x more (check k g t))) :
    passes x g ∧ After p w tail ty e (observe mode pair x more t) := by
  cases g with
  | none => exact ⟨rfl,ok⟩
  | some c =>
    simp only [check,observe] at ok
    split at ok
    · exact ⟨by assumption,ok⟩
    · contradiction

def paired (cut : Option Cut) := cut.any fun c => isPair c.result

theorem walk_sound {w : World} (ok : walk p ls cut inner ty depth budget s = some (t,left))
    (h : Valid x s)
    (callsReturn : Returns p w.mode cut more)
    (answer : After p w tail ty e (observe w.mode (paired cut) x more t)) :
    Execution p (.run (realize x tail s),active w s) e := by
  induction depth generalizing budget s t left x with
  | zero => contradiction
  | succ depth ih =>
    cases budget with
    | zero => contradiction
    | succ budget =>
      obtain ⟨⟨next,o⟩,row,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨i,hit,law⟩ := step_sound row h tail w
      cases next with
      | advance u g =>
        obtain ⟨⟨body,n⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        obtain ⟨pass,exit⟩ := check_pass answer
        obtain ⟨valid,scope,tick⟩ := law pass
        have fin := ih rest valid exit
        rw [scope] at fin
        exact .prepend hit (active w s) tick fin
      | fork c y n =>
        obtain ⟨⟨yes,b⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨⟨no,r⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        simp only [observe] at answer
        simp only [Next.Sound] at law
        apply Execution.prepend hit (active w s) law
        split at answer
        · next choose => rw [ite_eq_left choose]; exact ih first ⟨h.frame,h.saved⟩ answer
        · next skip => rw [ite_eq_right skip]; exact ih second ⟨h.frame,h.saved⟩ answer
      | trap kind =>
        cases eq
        simp only [observe,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at answer
        split at answer
        · next denied =>
          obtain ⟨top,exit⟩ := answer
          have empty : (realize x tail s).saved = [] := by
            simp only [realize,denied.2.1.2,top,List.map_nil,List.nil_append]
          have stop := (entry_denied p w.mode (realize x tail s) kind o).mpr ⟨denied.1,empty,denied.2.2⟩
          rw [exit,← stop]
          exact .prepend hit (active w s) law .done
        · contradiction
      | ret v =>
        obtain ⟨valid,tick⟩ := law
        dsimp only at eq
        split at eq
        · next empty =>
          obtain ⟨u,get,eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq
          obtain ⟨small,valueEq⟩ := returned_sound valid get
          have restore : (realize x tail s).saved = tail := by simp [realize,empty]
          have scope : active w s = w := by simp [active,empty,scopes]
          rw [restore,valueEq,scope] at tick
          rw [scope]
          cases tail with
          | nil =>
            simp only [observe,After] at answer
            rw [answer]
            exact .prepend hit w tick .done
          | cons f rest => exact .prepend hit w tick (answer small)
        · next f rest saved =>
          obtain ⟨live,back⟩ := resumed h saved valid tail
          have fin := ih eq live answer
          rw [back] at fin
          have restore : (realize x tail s).saved =
              mapSaved (Item.datum x) f :: (rest.map (mapSaved (Item.datum x)) ++ tail) := by
            simp only [realize,saved,List.map_cons,List.cons_append]
          rw [restore] at tick
          apply Execution.prepend hit (active w s) tick
          simp only [active,saved,List.length_cons,scopes]
          exact fin
      | direct d width g args =>
        dsimp only at eq
        split at eq
        · next c found =>
          obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨a,actual,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨⟨t,n⟩,rest,eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq
          obtain ⟨same,target⟩ := Option.filter_eq_some_iff.mp found
          subst cut
          have id := Nat.eq_of_beq_eq_true target
          subst g
          obtain ⟨small,bound⟩ := actual_sound h actual tail
          apply Execution.prepend hit (active w s) (law _ bound)
          rw [observe] at answer
          cases reply : more (a.eval x) with
          | fault | denied => rw [reply] at answer; contradiction
          | ok u v =>
            rw [reply] at answer
            let caller := realize x tail s
            apply callsReturn c rfl _ small u v reply ⟨caller.id,caller.frame,d⟩ caller.saved (active w s) e rfl
            intro fits
            obtain ⟨live,bind,scope⟩ := bind_result h fits tail d w
            have fin := ih rest live answer
            rw [bind,scope] at fin
            exact fin
        · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨get,bound,rest⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨live,ready⟩ := bind_sound h bound tail
          exact .prepend hit (active w s) (law _ ready) (ih rest (pushed h live d g) answer)

theorem recur_sound (ok : walk p ls (some c) true c.result depth budget (formal c) = some (body,left))
    (mode : Mode) (k : Nat) :
    Returns p mode (some c) (recur mode (isPair c.result) body k) := by
  induction k with
  | zero => intro _ _ _ _ _ _ bad; contradiction
  | succ k ih =>
    intro c' eq
    cases eq
    rintro n small a b out f rest w e rfl cont
    obtain ⟨live,eq⟩ := formal_valid c small (f::rest)
    rw [← eq]
    apply walk_sound (w := {w with memory := w.memory.enter}) ok live ih
    rw [recur] at out
    change After _ _ _ _ _ (observe w.mode (isPair c.result) (fun _ => n) _ body)
    rw [out]
    exact cont

theorem entry_sound {l : Layout}
    (walk : walk p ls cut false l.result depth budget (initial l) = some (t,left))
    (scalar : isPair l.result = false) (small : InBounds (l.params.map Prod.snd) x)
    (returns : Returns p mode cut more)
    (ans : Answers (observe mode (paired cut) x more t).observe e) :
    Execution p (Scalar.start l x mode) e := by
  obtain ⟨live,eq⟩ := initial_valid small
  rw [Scalar.start,← eq]
  apply walk_sound (w := {memory := .empty,mode}) walk live returns
  cases h : observe mode (paired cut) x more t <;> rw [h] at ans
  · simp only [After,value,scalar,Bool.false_eq_true,ite_false]; exact ans
  · exact ⟨rfl,ans⟩
  · contradiction

theorem reconstruct_sound (ok : reconstruct m plan budget = some b)
    (small : InBounds (plan.signature.params.map Prod.snd) x)
    (answer : Answers (b.run mode x k) e) :
    Execution m.image.code (Scalar.start plan.signature x mode) e := by
  obtain ⟨c,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨t,left⟩,outer,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨body,n⟩,inner,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have scalar : isPair plan.signature.result = false := by
    unfold guard at guarded
    split at guarded
    · next ok => simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).2
    · contradiction
  exact entry_sound outer scalar small (recur_sound inner mode k) answer

end Oath.BIR.Generic.Recursion
