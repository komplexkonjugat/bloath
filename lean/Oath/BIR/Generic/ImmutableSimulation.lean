import Oath.BIR.Generic.ImmutableSteps

/- A loop visit re-establishes the same borrowed slots and scalar
   captures. Visit fuel belongs to the proof, never to the machine. -/
namespace Oath.BIR.Generic.Immutable
open Recursion (extend)
set_option backward.match.sparseCases false

def Continues (p : Image) (xs : Views) (x : Scalar.Inputs) (w : World)
    (edge : Option Edge) (k : Loops.Resume) :=
  ∀ c src, edge = some (c,src) → ∀ s u n, Loops.Agrees p.main.layout x s c.frame u →
    Borrowed p.main xs u → k s = .returned n → Execution p.code (.run u,w) (.returned (.word n))

theorem check_pass (ok : observe xs call x s k (check site g t) = .returned n) :
    Loops.passes x s g ∧ observe xs call x s k t = .returned n := by
  cases g with
  | none => exact ⟨rfl,ok⟩
  | some c =>
    simp only [check,observe] at ok
    split at ok
    · exact ⟨by assumption,ok⟩
    · contradiction

theorem walk_sound (ok : walk p target edge depth budget offset f = some (t,left))
    (h : Loops.Agrees p.main.layout x s f u) (live : Borrowed p.main xs u)
    (outer : ∀ i, x (i+offset) = original i) (calls : Implements p target call)
    (more : Continues p xs original w edge k) (answer : observe xs call x s k t = .returned n) :
    Execution p.code (.run u,w) (.returned (.word n)) := by
  induction depth generalizing budget offset f t left u x with
  | zero => contradiction
  | succ depth ih =>
    cases budget with
    | zero => contradiction
    | succ budget =>
      obtain ⟨i,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
      rw [← h.here] at hit
      dsimp only at eq
      split at eq
      · next op _ =>
        split at eq
        · next same =>
          obtain ⟨⟨d,e⟩,get,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨⟨tail,r⟩,body,eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq
          rw [observe] at answer
          split at answer
          · contradiction
          · next v val =>
            apply access_sound hit same get h live calls val
            intro small
            exact ih body (bind_sound h small d) (live.write d v)
              (fun j => by rw [← Nat.add_assoc]; exact outer j) answer
        · contradiction
      · split at eq
        case isFalse => contradiction
        rename_i safe
        obtain ⟨⟨next,o⟩,row,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨ins,read,law⟩ := Loops.step_sound row h w
        cases Option.some.inj (read.symm.trans hit)
        cases next with
        | advance v g =>
          obtain ⟨⟨tail,r⟩,body,eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq
          obtain ⟨pass,rest⟩ := check_pass answer
          obtain ⟨_,valid,stable,move⟩ := law pass
          exact .prepend hit w move (ih body valid (live.stable safe stable) outer rest)
        | fork c y no =>
          obtain ⟨⟨_,_⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨⟨_,_⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
          cases eq
          simp only [observe] at answer
          simp only [Loops.Next.Sound] at law
          apply Execution.prepend hit w law
          split at answer
          · next choose => rw [ite_eq_left choose]; exact ih first (h.goto _) live outer answer
          · next skip => rw [ite_eq_right skip]; exact ih second (h.goto _) live outer answer
        | returned a =>
          cases eq
          cases answer
          exact .prepend hit w law .done
        | trap => cases eq; contradiction
        | jump j =>
          apply Execution.prepend hit w law
          dsimp only at eq
          split at eq
          · exact ih eq (h.goto j) live outer answer
          · next cut src _ =>
            split at eq
            · next head =>
              subst j
              obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
              obtain ⟨_,snap,eq⟩ := Option.bind_eq_some_iff.mp eq
              cases eq
              exact more cut src rfl _ _ _ (snapshot_sound h snap outer) live answer
            · exact ih eq (h.goto j) live outer answer

theorem visits_sound (r : recoverVisit p target = some t) (calls : Implements p target call)
    (fuel src : Nat) :
    Continues p xs x w (p.main.cut.map fun c => (c,src)) (visits t xs call x fuel) := by
  induction fuel generalizing src with
  | zero => intro _ _ _ _ _ _ _ _ bad; contradiction
  | succ k ih =>
    intro c j eq s u n h live answer
    obtain ⟨cut,get,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    simp only [recoverVisit,get] at r
    obtain ⟨⟨_,_⟩,ok,r⟩ := Option.bind_eq_some_iff.mp r
    split at r
    · cases r
      have more := ih c.latch
      rw [get,Option.map_some] at more
      exact walk_sound ok h live (fun _ => rfl) calls more answer
    · contradiction

theorem recover_sound (r : recover p target = some b) (calls : Implements p target call)
    (ty : xs.map Arg.ty = p.main.params) (ok : xs.all Arg.valid = true)
    (answer : b.run (views xs) call (scalars xs) k = .returned n) : returns p xs n := by
  obtain ⟨⟨_,_⟩,steps,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,visit,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
  cases r
  obtain ⟨h,live⟩ := initial_sound ty ok
  apply walk_sound (w := {memory := .empty,mode := .contract}) (original := scalars xs)
    (k := visits _ (views xs) call (scalars xs) k) steps h live (fun _ => rfl) calls _ answer
  intro c j edge
  obtain ⟨cut,get,eq⟩ := Option.map_eq_some_iff.mp edge
  cases eq
  exact visits_sound visit calls k c.preheader c c.preheader (by rw [get]; rfl)

end Oath.BIR.Generic.Immutable
