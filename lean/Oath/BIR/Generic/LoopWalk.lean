import Oath.BIR.Generic.LoopCuts

/- A preheader introduces a visit with its own continuation. Backedges
   can target an enclosing visit. Each such edge carries the complete
   simultaneous transfer, including the extents of owned arrays. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

structure Edge where
  cut : Cut
  state : Transfer

abbrev Key := Cut × Fields
def Edge.key (e : Edge) : Key := (e.cut,fields (schema e.state))
abbrev Path := Certificate Cond Word Edge
abbrev Env (α : Type) := Key → α
abbrev Resume := BIR.Values → Answer

def install (env : Env α) (key : Key) (v : α) : Env α :=
  fun other => if other = key then v else env other

def iterate (body : Resume → Resume) : Nat → Resume
  | 0 => fun _ => .fault
  | k+1 => body (iterate body k)

def observe (mode : Mode) (x : Inputs) (fuel : Nat) (s : BIR.Values) (env : Env Resume) :
    Path → Answer
  | .returned _ v => .returned (Output.eval x s v)
  | .trap _ k _ entry => if mode = .contract ∧ entry ∧ k = 4 then .denied else .fault
  | .guard _ c t => if c.eval x s then observe mode x fuel s env t else .fault
  | .branch _ c t f =>
    if c.eval x s then observe mode x fuel s env t else observe mode x fuel s env f
  | .resume _ e => env e.key (transfer x s e.state)
  | .enter _ e t =>
    let body := fun more v => observe mode x fuel v (install env e.key more) t
    iterate body fuel (transfer x s e.state)

def run (mode : Mode) (x : Inputs) (t : Path) (fuel : Nat) :=
  observe mode x fuel emptyValues (fun _ _ => .fault) t

def guarded (k : Site) (d : Scalar.Pred) (t : Path) : Path :=
  match d with
  | .lit true => t
  | _ => .guard k (.clause d) t

theorem guarded_eval (k : Site) (d : Scalar.Pred) (t : Path) :
    run mode x (guarded k d t) fuel = if d.eval x then run mode x t fuel else .fault := by
  unfold guarded
  split <;> rfl

def check (k : Site) : Option Cond → Path → Path
  | none,t => t
  | some c,t => .guard k c t

theorem check_pass (ok : Answers (observe mode x fuel s env (check k g t)) e) :
    passes x s g ∧ Answers (observe mode x fuel s env t) e := by
  cases g with
  | none => exact ⟨rfl,ok⟩
  | some c =>
    simp only [check,observe] at ok
    split at ok
    · exact ⟨by assumption,ok⟩
    · contradiction

def backs (cut : Cut) : Path → Bool
  | .resume k e => decide (e.cut = cut ∧ k.block = cut.latch)
  | .guard _ _ t | .enter _ _ t => backs cut t
  | .branch _ _ t f => backs cut t || backs cut f
  | .trap .. | .returned .. => false

def balanced (active : List Cut) : Path → Bool
  | .resume k e => active.contains e.cut && decide (k.block = e.cut.latch ∧ schema e.state = e.cut.cells)
  | .enter k e t => !active.contains e.cut && decide (k.block = e.cut.preheader ∧ schema e.state = e.cut.cells) &&
      backs e.cut t && balanced (e.cut::active) t
  | .guard _ _ t => balanced active t
  | .branch _ _ t f => balanced active t && balanced active f
  | .trap .. | .returned .. => true

def complete (cuts : List Cut) (t : Path) :=
  balanced [] t && cuts.all fun cut => backs cut t

-- Traversal allowance is shared across the two children. It bounds
-- reconstruction only. The existential in each root supplies visit fuel.
def walk (p : Code) (l : Layout) (cuts : List Cut) : Nat → Nat → Store → Option (Path × Nat)
  | 0,_,_ | _,0,_ => none
  | depth+1,budget+1,f => do
    let (next,o) ← step p l f
    let k := site l f
    match next with
    | .advance v g =>
      let (tail,left) ← walk p l cuts depth budget v
      return (check k g tail,left)
    | .fork c y n =>
      let (yes,left) ← walk p l cuts depth budget (f.goto y)
      let (no,rest) ← walk p l cuts depth left (f.goto n)
      return (.branch k c yes no,rest)
    | .returned v => return (.returned k v,budget)
    | .trap kind => return (.trap k kind o true,budget)
    | .jump j =>
      match cuts.find? (fun cut => cut.header == j) with
      | none => walk p l cuts depth budget (f.goto j)
      | some cut =>
        let xs ← cut.snapshot f
        if f.block = cut.preheader then
          let (body,left) ← walk p l cuts depth budget cut.frame
          return (.enter k ⟨cut,xs⟩ body,left)
        else if f.block = cut.latch then return (.resume k ⟨cut,xs⟩,budget)
        else none

def reconstruct (m : V31.Module) (plan : Plan) (budget : Nat) : Option Path := do
  let l := plan.signature
  let (t,_) ← walk m.image.code l plan.cuts (pathDepth budget) budget (initial l)
  if complete plan.cuts t then some t else none

structure Link where
  image : V31.Module
  plan : Plan
  path : Path

def recover (wire name : List Nat) (budget : Nat) : Option Link := do
  let image ← V31.decodeModule wire
  let plan ← layout image name
  return ⟨image,plan,← reconstruct image plan budget⟩

theorem linked (ok : (recover wire name budget).any test = true) :
    ∃ p plan t, V31.decodeModule wire = some p ∧ layout p name = some plan ∧
      reconstruct p plan budget = some t ∧ test ⟨p,plan,t⟩ = true := by
  unfold recover at ok
  cases dec : V31.decodeModule wire with
  | none => rw [dec] at ok; contradiction
  | some p =>
    simp only [dec,Option.bind_eq_bind,Option.bind_some] at ok
    cases sig : layout p name with
    | none => rw [sig] at ok; contradiction
    | some plan =>
      simp only [sig,Option.bind_some] at ok
      cases r : reconstruct p plan budget with
      | none => rw [r] at ok; contradiction
      | some t => rw [r] at ok; exact ⟨p,plan,t,rfl,sig,r,ok⟩

def Resumes (p : Code) (l : Layout) (x : Inputs) (w : World) (env : Env Resume) :=
  ∀ key s u e, Agrees l x s key.1.frame u →
    Answers (env key s) e → Execution p (.run u,w) e

-- Invariant at the header: the concrete state agrees with all the
-- declared cells and captures. The induction hypothesis can be used
-- at any such state, only with strictly fewer remaining visits.
theorem Resumes.iterate_sound (h : Resumes p l x w env) (key : Key) (body : Resume → Resume)
    (step : ∀ more, Resumes p l x w (install env key more) →
      ∀ s u e, Agrees l x s key.1.frame u →
        Answers (body more s) e → Execution p (.run u,w) e)
    (fuel : Nat) :
    ∀ s u e, Agrees l x s key.1.frame u →
      Answers (iterate body fuel s) e → Execution p (.run u,w) e := by
  induction fuel with
  | zero => intro _ _ _ _ bad; contradiction
  | succ k ih =>
    apply step
    intro next s u e a
    unfold install
    split
    · subst next; exact ih s u e a
    · exact h next s u e a

theorem walk_sound {w : World} (ok : walk p l cuts depth budget f = some (t,left))
    (h : Agrees l x s f u) (continuations : Resumes p l x w env)
    (answer : Answers (observe w.mode x fuel s env t) e) :
    Execution p (.run u,w) e := by
  induction depth generalizing budget f t left s u env e with
  | zero => contradiction
  | succ depth ih =>
    cases budget with
    | zero => contradiction
    | succ budget =>
      obtain ⟨⟨next,o⟩,row,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨i,hit,law⟩ := step_sound row h w
      cases next with
      | advance v g =>
        obtain ⟨⟨tail,n⟩,more,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        obtain ⟨pass,rest⟩ := check_pass answer
        obtain ⟨_,valid,_,move⟩ := law pass
        exact .prepend hit w move (ih more valid continuations rest)
      | fork c y n =>
        obtain ⟨⟨yes,b⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨⟨no,r⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        simp only [observe] at answer
        simp only [Next.Sound] at law
        apply Execution.prepend hit w law
        split at answer
        · next choose => rw [ite_eq_left choose]; exact ih first (h.goto _) continuations answer
        · next skip => rw [ite_eq_right skip]; exact ih second (h.goto _) continuations answer
      | returned a =>
        cases eq
        change e = .returned (.word (a.eval x s)) at answer
        subst e
        exact .prepend hit w law .done
      | trap k =>
        cases eq
        simp only [observe] at answer
        split at answer
        · next denied =>
          have stop := (entry_denied p w.mode u k o).mpr ⟨denied.1,h.top,denied.2.2⟩
          change e = .denied at answer
          rw [answer,← stop]
          exact .prepend hit w law .done
        · contradiction
      | jump j =>
        apply Execution.prepend hit w law
        dsimp only at eq
        split at eq
        · exact ih eq (h.goto j) continuations answer
        · next cut found =>
          have matchHead := List.find?_some found
          have dest : cut.header = j := Nat.eq_of_beq_eq_true matchHead
          subst j
          obtain ⟨xs,snap,eq⟩ := Option.bind_eq_some_iff.mp eq
          have valid := h.snapshot snap
          let edge : Edge := ⟨cut,xs⟩
          split at eq
          · obtain ⟨⟨body,n⟩,bodyOk,eq⟩ := Option.bind_eq_some_iff.mp eq
            cases eq
            let visit := fun more s => observe w.mode x fuel s (install env edge.key more) body
            exact continuations.iterate_sound edge.key visit
              (fun _ resumes _ _ _ a r => ih bodyOk a resumes r) fuel _ _ e valid answer
          · split at eq
            · cases eq; exact continuations edge.key _ _ e valid answer
            · contradiction

theorem reconstruct_sound (ok : reconstruct m plan budget = some t)
    (small : InBounds (plan.signature.params.map Prod.snd) x)
    (answer : Answers (run mode x t fuel) e) :
    Execution m.image.code (Scalar.start plan.signature x mode) e := by
  obtain ⟨⟨path,_⟩,steps,eq⟩ := Option.bind_eq_some_iff.mp ok
  change (if complete plan.cuts path then some path else none) = some t at eq
  split at eq
  · cases eq
    exact walk_sound (w := {memory := .empty,mode}) steps (initial_agrees small)
      (env := fun _ _ => .fault) (fun _ _ _ _ _ bad => False.elim bad) answer
  · contradiction

-- Refuse an incomplete backedge or an inconsistent snapshot even when
-- the proposed execution would not inspect the missing cell.
theorem complete_of_reconstruct (ok : reconstruct p plan budget = some t) :
    complete plan.cuts t = true := by
  obtain ⟨⟨path,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  change (if complete plan.cuts path then some path else none) = some t at eq
  split at eq
  · cases eq; assumption
  · contradiction

theorem missing_backedge (mem : cut ∈ plan.cuts) (absent : backs cut t = false) :
    reconstruct p plan budget ≠ some t := by
  intro ok
  have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (complete_of_reconstruct ok)).2 cut mem
  rw [absent] at hit; contradiction

theorem stale_slot {cut : Cut} (h : Agrees l x s f u) (ok : cut.snapshot f = some xs)
    (get : cut.cells.lookup i = some k) (wrong : u.frame.get (.slot i) ≠ some old) :
    (k.variable i).datum x (transfer x s xs) ≠ old := by
  have read : cut.frame.get (.slot i) = some (k.variable i) := by simp [Cut.frame,get]
  have live := ((h.snapshot ok).live _ _ read).2
  intro eq
  rw [eq] at live
  exact wrong live

theorem missing_live {cut : Cut} {f : Store} (get : cut.cells.lookup i = some k)
    (missing : f.get (.slot i) = none) : cut.snapshot f = none := by
  unfold Cut.snapshot
  split
  · cases ok : gather f cut.cells with
    | none => rfl
    | some xs =>
      obtain ⟨_,read,_⟩ := gather_read (x := fun _ => 0) (s := emptyValues) ok get
      rw [missing] at read; contradiction
  · rfl

theorem wrong_extent {f : Store} (read : f.get (.slot slot) = some (.bytes n a)) (bad : n ≠ size) :
    bytes f slot size = none := by
  rw [bytes,read]
  change (if n = size then some a else none) = none
  exact ite_eq_right bad

theorem outside (bad : n ≤ i.eval x s) (b : Bounds) :
    (indexGuard i n b).eval x s = false := by
  apply Bool.eq_false_iff.mpr
  exact fun pass => Nat.not_lt_of_ge bad ((indexGuard_iff i n b).mp pass).2

end Oath.BIR.Generic.Loops
