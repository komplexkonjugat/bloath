import Oath.Ground.Replies

/- A loop in the generic packet machine. The header tests the raw result
   word. Each trip computes f32 0 / 0, with a fresh quiet NaN choice.
   Rotation keeps the entry guard and replaces the jump back to the
   header with a copy of the test at the bottom of the loop. -/
namespace Oath.Ground.LoopExample
open Oath.BIR.Generic Replies
set_option backward.match.sparseCases false

def payload := 0xffc00001
def test : Instruction := {action := .switch 1 [(payload,2)] 1}
def divide : FP.Op := .binary .f32 19 0 0
def body : Instruction := {action := .fp (.reg 1) divide}
def back : Instruction := {action := .jump 0}
def leave : Instruction := {action := .ret 1}

def code (rotated : Bool) : Code :=
  [(⟨0,0,0⟩,test),(⟨0,1,0⟩,body),(⟨0,1,1⟩,if rotated then test else back),(⟨0,2,0⟩,leave)]

def state (block pc x : Nat) : State :=
  ⟨0,⟨block,pc,fun i => if i = .reg 1 then some (.word x)
    else if i = .reg 0 then some (.word 0) else none⟩,[]⟩

def atRow (w : World) (block pc x : Nat) : Config := (.run (state block pc x),w)
def result (w : World) (x : Nat) : Config :=
  (.stop (state 2 0 x) (.returned (.word x)),{w with memory := w.memory.unwind})

def dest (x : Nat) : Nat := ([(payload,2)].lookup x).getD 1

variable {p : Code} {i j : Config} {w : World} {x : Nat}

theorem tick {s : State} {row : Instruction} {c : Control} {m : Memory}
    (hit : fetch p (point s) = some row) (ordinary : row.action.floating = false)
    (step : execute p w.mode s w.memory row = .tick c m) :
    Wide p (.run s,w) j ↔ j = (c,{w with memory := m}) :=
  ⟨fun h => (tick_iff hit w step).mp (Wide.ordinary hit ordinary h),
   fun h => .canonical ((tick_iff hit w step).mpr h)⟩

theorem header (rotated : Bool) :
    Wide (code rotated) (atRow w 0 0 x) j ↔ j = atRow w (dest x) 0 x :=
  tick (row := test) (s := state 0 0 x) (c := .run (state (dest x) 0 x))
    (m := w.memory) rfl rfl rfl

theorem written (x y : Nat) :
    (state 1 0 x).write (.reg 1) (.word y) divide.kill = state 1 1 y := by
  unfold state BIR.Stack.write BIR.Frame.write
  congr 2
  funext i
  by_cases e : i = BIR.Loc.reg 1
  · subst i; rfl
  · have kill : divide.kill = none := rfl
    simp only [ite_eq_right e,kill,reduceCtorEq,ite_false]

theorem choices (rotated : Bool) :
    Wide (code rotated) (atRow w 1 0 x) j ↔
      ∃ y, Produced .f32 FP.f32.nan y ∧ j = atRow w 1 1 y := by
  have hit : fetch (code rotated) (point (state 1 0 x)) = some body := rfl
  have eval : divide.eval (state 1 0 x) = some FP.f32.nan := rfl
  unfold atRow
  rw [Wide.float_iff hit (d := .reg 1) rfl eval]
  simp only [written]
  rfl

theorem jump : Wide (code false) (atRow w 1 1 x) j ↔ j = atRow w 0 0 x :=
  tick (row := back) (s := state 1 1 x) (c := .run (state 0 0 x))
    (m := w.memory) rfl rfl rfl

theorem repeated : Wide (code true) (atRow w 1 1 x) j ↔ j = atRow w (dest x) 0 x :=
  tick (row := test) (s := state 1 1 x) (c := .run (state (dest x) 0 x))
    (m := w.memory) rfl rfl rfl

theorem returned (rotated : Bool) : Wide (code rotated) (atRow w 2 0 x) j ↔ j = result w x :=
  tick (row := leave) (s := state 2 0 x) (c := .stop (state 2 0 x) (.returned (.word x)))
    (m := w.memory.unwind) rfl rfl rfl

abbrev Mask := Bool → Nat → Bool
def Checked (bad : Mask) := Valid (allowed .f32) bad labels (correct .f32)

-- Only the simulation refers to a menu. Both programs keep every
-- production available, including ones missed by a proposed menu.
inductive Phase (w : World) (bad : Mask) : Config → Prop where
  | entry (x : Nat) : Phase w bad (atRow w 0 0 x)
  | body (x : Nat) : Phase w bad (atRow w 1 0 x)
  | latch (x : Nat) : safe (allowed .f32) bad labels (correct .f32) (some x) →
      Phase w bad (atRow w 1 1 x)
  | leave (x : Nat) : Phase w bad (atRow w 2 0 x)
  | stop (x : Nat) : Phase w bad (result w x)

variable {bad : Mask}

theorem tested (x : Nat) : Phase w bad (atRow w (dest x) 0 x) := by
  unfold dest
  rw [List.lookup_cons]
  cases x == payload
  · exact .body x
  · exact .leave x

def extra : Config → Bool
  | (.run s,_) => s.frame.block == 1 && s.frame.pc == 1
  | _ => false

def rewind : Config → Config
  | (.run s,w) => (.run (s.goto 0),w)
  | i => i

theorem advance (checked : Checked bad) (here : Phase w bad i) (edge : Wide (code true) i j) :
    Phase w bad j ∧
      (if extra i then Wide (code false) i (rewind i) ∧ Wide (code false) (rewind i) j
       else Wide (code false) i j) := by
  cases here with
  | entry x =>
    have eq := (header true).mp edge
    subst j
    exact ⟨tested _,(header false).mpr rfl⟩
  | body x =>
    obtain ⟨y,h,rfl⟩ := (choices true).mp edge
    have ok := (allBranches checked h).2 1 (some y) (.more .nil ⟨Bool.false_ne_true,h⟩)
    exact ⟨.latch y ok,(choices false).mpr ⟨y,h,rfl⟩⟩
  | latch x _ =>
    have eq := repeated.mp edge
    subst j
    exact ⟨tested _,jump.mpr rfl,(header false).mpr rfl⟩
  | leave x =>
    have eq := (returned true).mp edge
    subst j
    exact ⟨.stop _,(returned false).mpr rfl⟩
  | stop x =>
    cases edge with
    | canonical h => obtain ⟨r,_⟩ := h; exact nomatch r

def aligned (w : World) (bad : Mask) (i j : Config) := i = j ∧ Phase w bad i

def matchStep (w : World) (checked : Checked bad) :
    Matcher (Wide (code true)) (Wide (code false)) (aligned w bad) (fun _ _ => 0) := by
  rintro i j _ ⟨rfl,here⟩ edge
  have h := advance checked here edge
  refine ⟨j,?_⟩
  by_cases e : extra i = true
  · have twice := ite_eq_left e ▸ h.2
    exact ⟨.more (.more .nil twice.1) twice.2,⟨rfl,h.1⟩,fun z => nomatch z⟩
  · have once := ite_eq_right e ▸ h.2
    exact ⟨.more .nil once,⟨rfl,h.1⟩,fun z => nomatch z⟩

def rotation (w : World) (checked : Checked bad) : Link (Wide (code true)) (Wide (code false)) :=
  Link.ofMatcher (rel := aligned w bad) (rank := fun _ _ => 0) (matchStep w checked)

theorem simulate (checked : Checked bad) {n : Nat}
    (path : Path (Wide (code true)) (atRow w 0 0 x) n j) :
    ∃ m, Path (Wide (code false)) (atRow w 0 0 x) m j ∧ Phase w bad j := by
  obtain ⟨m,k,p,h,_⟩ := track (rotation w checked) (s := atRow w 0 0 x) ⟨rfl,.entry x⟩ path
  exact ⟨m,h.1.symm ▸ p,h.2⟩

theorem infinite (checked : Checked bad) (run : Nat → Config) (start : run 0 = atRow w 0 0 x)
    (edges : ∀ n, Wide (code true) (run n) (run (n+1))) :
    ∃ (src : Nat → Config) (cut : Nat → Nat), src 0 = atRow w 0 0 x ∧
      (∀ k, Wide (code false) (src k) (src (k+1))) ∧
      Correspondence (rotation w checked) (fun i => i.2.history) (fun i => i.2.history) run src cut :=
  forever (rotation w checked) (matchStep w checked) _ _ (fun h => congrArg (·.2.history) h.1)
    run ⟨start,start.symm ▸ Phase.entry x⟩ edges

-- Two schedules from exactly the same entry. The negative payload exits
-- after one turn. Repeated canonical choices keep the loop running.
def initial (w : World) := atRow w 0 0 FP.f32.nan

theorem exits (w : World) :
    Path (Wide (code true)) (initial w) 4 (result w payload) ∧
    ∃ n, Path (Wide (code false)) (initial w) n (result w payload) := by
  have entry : Wide (code true) (initial w) (atRow w 1 0 FP.f32.nan) := (header true).mpr rfl
  have write : Wide (code true) (atRow w 1 0 FP.f32.nan) (atRow w 1 1 payload) :=
    (choices true).mpr ⟨payload,lost.1,rfl⟩
  have take : Wide (code true) (atRow w 1 1 payload) (atRow w 2 0 payload) := repeated.mpr rfl
  have path : Path (Wide (code true)) (initial w) 4 (result w payload) :=
    .more (.more (.more (.more .nil entry) write) take) ((returned true).mpr rfl)
  obtain ⟨n,h,_⟩ := simulate (signs .f32) path
  exact ⟨path,n,h⟩

def turn (w : World) (tested : Bool) := atRow w 1 tested.toNat FP.f32.nan

def spin (w : World) : Nat → Config
  | 0 => initial w
  | n+1 => turn w (Nat.rec false (fun _ b => !b) n)

theorem spins (w : World) :
    (∀ n, Wide (code true) (spin w n) (spin w (n+1))) ∧
    ∃ (src : Nat → Config) (cut : Nat → Nat), src 0 = initial w ∧
      (∀ k, Wide (code false) (src k) (src (k+1))) ∧
      Correspondence (rotation w (signs .f32)) (fun i => i.2.history) (fun i => i.2.history)
        (spin w) src cut := by
  have edges (n : Nat) : Wide (code true) (spin w n) (spin w (n+1)) := by
    cases n with
    | zero => exact (header true).mpr rfl
    | succ n =>
      suffices ∀ b, Wide (code true) (turn w b) (turn w (!b)) from this _
      intro b
      cases b with
      | false => exact (choices true).mpr ⟨_,.inl rfl,rfl⟩
      | true => exact repeated.mpr rfl
  exact ⟨edges,infinite (signs .f32) (spin w) (w := w) (x := FP.f32.nan) rfl edges⟩

end Oath.Ground.LoopExample
