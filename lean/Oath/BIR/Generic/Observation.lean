import Oath.BIR.Generic.Counterexamples
import Oath.BIR.Generic.Representation

/- The observable stop of a closed packet execution. A requires trap
   has two sites: the caller in the exit and the failed clause at the
   suspended callee's PC. No other trap may carry a caller. -/
namespace Oath.BIR.Generic.OCV
set_option backward.match.sparseCases false

abbrev Location := Nat × Origin

-- Hash computation is a file adapter. Selection still requires the exact
-- digest and consumer binding, independently of any collision assumption.
def intact (expected recorded binding requested : List Nat) :=
  decide (expected = recorded ∧ binding = requested)

theorem intact_iff : intact h d b a = true ↔ h = d ∧ b = a := by
  simp [intact]

-- v32 can encode a negative scalar literal sign extended to 64 bits.
-- Recover a narrow word only if it denotes the exact same signed integer.
-- The ordinary projection already handles literals within the raw width.
def narrow (t : Integer) (v : Nat) : Option Nat :=
  let z := Integer.value ⟨64,true⟩ v
  if t.signed ∧ 0 < t.bits ∧ t.bits < 64 ∧ v < 2^64 ∧ z < 0 ∧ t.fits z then
    some (t.encode z)
  else none

theorem narrow_exact {t : Integer} (ok : narrow t v = some n) :
    n < t.modulus ∧ t.value n = Integer.value ⟨64,true⟩ v := by
  simp only [narrow] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨Integer.encode_range .., Integer.value_encode h.2.1 h.2.2.2.2.2⟩
  contradiction

private def literal (l : V31.Layout) (r : V31.Row) : V31.Row := Id.run do
  let .Const d (.scalar (.number t) v) := r.op | return r
  let .effect _ := r.instruction.action | return r
  unless r.ownership.isNone && l.reg d == some (.number t) do return r
  let some n := narrow t v | return r
  return {r with instruction := {r.instruction with action := .literal d n}}

def code (m : V31.Module) : Code :=
  let frames := m.frames.map fun f =>
    let l := f.fn.layout {types := m.types}
    let blocks := f.fn.blocks.map fun b => {b with rows := b.rows.map (literal l)}
    {f with fn := {f.fn with blocks}}
  {m with frames}.image.code

inductive Result where
  | normal (value : Nat)
  | trap (kind : Nat) (site : Location) (clause : Option Location := none)
  deriving DecidableEq

def stopped (p : Code) (s : State) : Exit → Option Result
  | .returned (.word n) => some (.normal n)
  | .trap 4 o (some f) => do
    let i ← fetch p (point s)
    if i.action = .trap 4 ∧ s.saved.isEmpty = false ∧ blame p s 4 i.origin = (f,o) then
      return .trap 4 (f,o) (some (s.id,i.origin))
    else none
  | .trap k o none => do
    guard (k ≤ 3 ∨ k = 5 ∨ k = 8)
    return .trap k (s.id,o)
  | _ => none

def run (p : Code) : Nat → Config → Option Result
  | _,(.stop s e,_) => stopped p s e
  | 0,(.run _,_) => none
  | n+1,(.run s,w) =>
    match (dispatch p (.run s,w) : Packets.Op (.run s)) with
    | .tick c m => run p n (c,{w with memory := m})
    | _ => none

theorem run_sound {p : Code} {i entry : Config} (ok : run p n i = some r)
    (seen : Reachable p entry i) :
    ∃ e s w, Execution p i e ∧ Reachable p entry (.stop s e,w) ∧ stopped p s e = some r := by
  induction n generalizing i with
  | zero =>
    obtain ⟨ctl,w⟩ := i
    cases ctl with
    | run => contradiction
    | stop s e => exact ⟨e,s,w,.done,seen,ok⟩
  | succ n ih =>
    obtain ⟨ctl,w⟩ := i
    cases ctl with
    | stop s e => exact ⟨e,s,w,.done,seen,ok⟩
    | run s =>
      rw [run] at ok
      cases step : (dispatch p (.run s,w) : Packets.Op (.run s)) <;> rw [step] at ok
      · obtain ⟨e,z,u,fin,last,obs⟩ := ih ok (.step seen (by unfold Step; rw [step]; exact ⟨(),rfl⟩))
        exact ⟨e,z,u,.tick step fin,last,obs⟩
      all_goals contradiction

theorem trap_excludes_return (ok : run p n i = some (.trap k site clause)) :
    ∀ x, ¬ Execution p i (.returned (.word x)) := by
  obtain ⟨e,s,w,fin,_,obs⟩ := run_sound ok .start
  intro x normal
  rw [← fin.deterministic normal] at obs
  simp [stopped] at obs

theorem requires_site (ok : stopped p s (.trap 4 o (some f)) = some r) :
    ∃ i, fetch p (point s) = some i ∧ i.action = .trap 4 ∧ s.saved.isEmpty = false ∧
      blame p s 4 i.origin = (f,o) ∧ r = .trap 4 (f,o) (some (s.id,i.origin)) := by
  cases get : fetch p (point s) with
  | none => simp [stopped,get] at ok
  | some i =>
    simp only [stopped,get,bind,pure,Option.bind] at ok
    split at ok
    · rename_i yes
      cases ok
      exact ⟨i,rfl,yes.1,yes.2.1,yes.2.2,rfl⟩
    contradiction

-- Check the observation and the independent consumer coordinate together.
-- A mismatch binds both values. The proof of the requested value is checked
-- separately by the corresponding point or direct reference judgment.
structure Point where
  inputs : Immutable.Inputs
  expected : Option Nat
  observed : Result
  deriving DecidableEq

def Point.valid (x : Point) : Bool :=
  match x.expected,x.observed with
  | none,.trap .. => true
  | some a,.normal b => decide (a ≠ b)
  | _,_ => false

def confirm (p : Code) (steps : Nat) (i : Config) (chosen : Immutable.Inputs) (x : Point) :=
  decide (x.inputs = chosen) && x.valid && decide (run p steps i = some x.observed)

theorem confirmed {x : Point} (ok : confirm p steps i chosen x = true) :
    x.inputs = chosen ∧ x.valid = true ∧
    ∃ e s w, Execution p i e ∧ Reachable p i (.stop s e,w) ∧ stopped p s e = some x.observed := by
  simp only [confirm,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,run_sound ok.2 .start⟩

theorem excludes {x : Point} (ok : confirm p steps i chosen x = true)
    (diff : x.observed ≠ .normal n) : ¬ Execution p i (.returned (.word n)) := by
  obtain ⟨_,_,e,_,_,fin,_,obs⟩ := confirmed ok
  intro good
  rw [← fin.deterministic good] at obs
  exact diff (Option.some.inj obs.symm)

theorem reference_diff {x : Point} (ok : confirm p steps i chosen x = true)
    (ref : run q steps j = some (.normal n)) (value : x.expected.all (fun a => decide (a = n)) = true) :
    Execution q j (.returned (.word n)) ∧ ¬ Execution p i (.returned (.word n)) := by
  obtain ⟨e,_,_,fin,_,obs⟩ := run_sound ref .start
  constructor
  · cases e with
    | returned v => cases v <;> cases obs; exact fin
    | trap k o f =>
      cases f with
      | none =>
        simp only [stopped] at obs
        obtain ⟨_,_,bad⟩ := Option.bind_eq_some_iff.mp obs
        cases bad
      | some f =>
        by_cases h : k = 4
        · subst k
          obtain ⟨_,_,_,_,_,bad⟩ := requires_site obs
          contradiction
        simp [stopped,h] at obs
    | _ => contradiction
  · apply excludes ok
    intro eq
    have valid := (confirmed ok).2.1
    rw [Point.valid,eq] at valid
    cases h : x.expected with
    | none => rw [h] at valid; contradiction
    | some a =>
      rw [h] at valid value
      exact of_decide_eq_true (show decide (a ≠ n) = true from valid)
        (of_decide_eq_true (show decide (a = n) = true from value))

/- A trap has only a domain obligation, regardless of its wire tag.
   The older point-root predicates use the same domain branch for all
   traps. The actual tag, including assertions, is checked by confirm. -/
def Point.obligation (x : Point) : Failure :=
  match x.expected,x.observed with
  | some a,.normal b => .mismatch a b
  | _,_ => .trap .bounds none

open Immutable Term

-- A point may use any admitted word telescope. Specialize the consumer's
-- two selected slots in argument order, independently of the witness.
def applied (f : Term) (quoteWord : Nat → Term) (xs : Inputs) :=
  xs.foldl (fun g a => g ⋆ quoteWord a.value) f

private theorem applied_compact (lib : Signed D) (xs : Inputs) (h : Conv D f g) :
    Conv D (applied f compact xs) (applied g numeral xs) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons a xs ih =>
    exact ih (h.app (Scalar.compact_denotes lib.base lib.bit0 lib.bit1 a.value))

structure Words where
  domain : Nat
  function : Nat

structure Words.Reads (c : Words) (D : Defs) (xs : Inputs) (inside : Bool) (value : Nat) : Prop where
  domain : Truth D (applied (glob c.domain) numeral xs) inside
  answer : Denotes D (applied (glob c.function) numeral xs) value

def scalarRoots (c : Words) (x : Point) (m : Module) :=
  let d := holdsT (applied (glob c.domain) compact x.inputs)
  Recursion.signedLibrary m && match x.expected with
  | none => decide (rootAt m (m.length-1) = some d)
  | some a => decide (rootAt m (m.length-2) = some d ∧
      rootAt m (m.length-1) =
        some (ident N (applied (glob c.function) compact x.inputs) (compact a)))

theorem scalar_sound {c : Words} {x : Point} (h : Checked m D)
    (spec : c.Reads D x.inputs inside value) (ok : scalarRoots c x m = true) (valid : x.valid = true) :
    inside = true ∧ x.observed ≠ .normal value := by
  obtain ⟨lib,roots⟩ := Bool.and_eq_true_iff.mp ok
  have l := Recursion.signed_checked h lib
  have dom := (applied_compact l _ (.refl _)).trans spec.domain
  cases a : x.expected with
  | none =>
    rw [a] at roots
    refine ⟨h.holds l.base (h.root (of_decide_eq_true roots)) dom,?_⟩
    intro eq
    rw [Point.valid,eq,a] at valid
    contradiction
  | some want =>
    rw [a] at roots
    obtain ⟨guard,answer⟩ := of_decide_eq_true roots
    have ref := (applied_compact l _ (.refl _)).trans spec.answer
    have same := h.nat (h.root answer) ref (Scalar.compact_denotes l.base l.bit0 l.bit1 want)
    refine ⟨h.holds l.base (h.root guard) dom,?_⟩
    intro eq
    rw [Point.valid,eq,a] at valid
    exact of_decide_eq_true (show decide (want ≠ value) = true from valid) same.symm

def viewRoots (c : Spec) (x : Point) (m : Module) :=
  Immutable.pinned m && c.pinned m && c.counterRoots x.inputs m x.obligation &&
    decide (x.inputs.map Arg.ty = c.params)

theorem view_sound {c : Spec} (h : Checked m D) (spec : c.Interprets s)
    (ok : viewRoots c x m = true) (valid : x.valid = true) :
    s.safe x.inputs = true ∧ ∀ n, s.post x.inputs n → x.observed ≠ .normal n := by
  simp only [viewRoots,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lib,pins⟩,roots⟩,ty⟩ := ok
  obtain ⟨safe,diff⟩ := c.counter_sound h (pins_of_checked h lib) (c.equations h pins) spec ty roots
  refine ⟨safe,?_⟩
  obtain ⟨xs,_|want,got⟩ := x <;> cases got
  · contradiction
  · intro _ _; nofun
  · intro n post eq
    cases eq
    exact diff _ post rfl
  contradiction

theorem scalar_refutes {c : Words} (h : Checked m D)
    (spec : c.Reads D xs inside value) (roots : scalarRoots c x m = true)
    (ok : confirm p steps i xs x = true) :
    inside = true ∧ ¬ Execution p i (.returned (.word value)) := by
  rw [← (confirmed ok).1] at spec
  obtain ⟨yes,diff⟩ := scalar_sound h spec roots (confirmed ok).2.1
  exact ⟨yes,excludes ok diff⟩

theorem view_refutes {c : Spec} (h : Checked m D) (spec : c.Interprets s)
    (roots : viewRoots c x m = true) (ok : confirm p steps (start xs) xs x = true) :
    s.safe xs = true ∧ ∀ n, s.post xs n → ¬ Execution p (start xs) (.returned (.word n)) := by
  obtain ⟨inside,diff⟩ := view_sound h spec roots (confirmed ok).2.1
  rw [(confirmed ok).1] at inside diff
  exact ⟨inside,fun n post => excludes ok (diff n post)⟩

end Oath.BIR.Generic.OCV
