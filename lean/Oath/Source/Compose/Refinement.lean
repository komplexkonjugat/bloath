import Oath.Source.Compose.Stage

/- A source invocation determines its entry configuration, the set of
   possible results, how each result is observed and whether it diverges.
   The exit relation uses the *original* source map throughout a release.
   Neither execution fuel nor a choice of NaN payload is an argument. -/
namespace Oath.Source.Compose
open Ground (Eventually must)
open BIR.Generic (World Wide Code Config Exit)
open BIR.Generic.V31 (Module decodeModule)
open Control (Infinite)
set_option backward.match.sparseCases false

structure Invocation (α : Type) where
  entry : Config
  results : α → Prop
  observes : α → Config → Prop
  diverges : Prop
  defined : Prop := True
  finite : Prop := False

variable {α : Type} {a : Invocation α} {p : Code} {m : Module} {id : Nat}

def Invocation.post (a : Invocation α) (j : Config) := ∃ o, a.results o ∧ a.observes o j

structure Agrees (p : Code) (a : Invocation α) : Prop where
  termination : a.finite ∨ (∃ o, a.results o) → Eventually (must (Wide p)) a.post a.entry
  forward : ∀ o, a.results o → ∃ n j, Ground.Path (Wide p) a.entry n j ∧ a.observes o j
  backward : a.defined → ∀ {n st e u}, Ground.Path (Wide p) a.entry n (.stop st e,u) → a.post (.stop st e,u)
  divergence : a.defined → (a.diverges ↔ Infinite (Wide p) a.entry)

theorem promote {r : Config → Config → Prop} {g h : Config → Prop}
    (run : Eventually (must r) g i) (sub : ∀ j, g j → h j) : Eventually (must r) h i := by
  induction run with
  | done _ hit => exact .done _ (sub _ hit)
  | step _ _ move _ ih => exact .step _ _ move ih

def scalar (id : Nat) (f : Scalar.Function) (x : Scalar.Inputs) (w : World) :
    Invocation Scalar.Outcome where
  entry := Scalar.entry id f x w
  results o := f.eval w.mode x = some o
  observes o j := ∃ s origin, j = (.stop s (o.exit origin),{w with memory := w.memory.unwind})
  diverges := False
  finite := True

theorem scalar_agrees (h : Scalar.Refines p id f) (x w) : Agrees p (scalar id f x w) := by
  obtain ⟨run,⟨o,n,s,origin,ans,path⟩,back⟩ := h x w
  have obs {j} (ok : Scalar.Post w (f.eval w.mode x) j) : (scalar id f x w).post j := by
    obtain ⟨v,t,l,e,rfl⟩ := ok
    exact ⟨v,e,t,l,rfl⟩
  refine ⟨fun _ => promote run (fun _ => obs),?_,fun _ _ _ _ _ q => obs (back q),
    fun _ => ⟨False.elim,exclusive ?_ run⟩⟩
  · intro v eq
    cases Option.some.inj (ans.symm.trans eq)
    exact ⟨n,_,path,s,origin,rfl⟩
  · rintro _ _ ⟨_,_,_,_,rfl⟩ e; exact Scalar.stopped e

def numeric (id : Nat) (f : Numeric.Function) (x : Numeric.Inputs) (w : World) :
    Invocation Exit where
  entry := Numeric.entry id f x w
  results := f.body.Runs w.mode {inputs := x}
  observes e j := ∃ st, j = (.stop st e,{w with memory := w.memory.unwind})
  diverges := False
  finite := True

theorem numeric_agrees (h : Numeric.Refines p id f) (x w) : Agrees p (numeric id f x w) := by
  obtain ⟨run,forward,back⟩ := h x w
  refine ⟨fun _ => promote run ?_,?_,?_,fun _ => ⟨False.elim,exclusive ?_ run⟩⟩
  · rintro _ ⟨s,e,r,rfl⟩; exact ⟨e,r,s,rfl⟩
  · intro e r
    obtain ⟨_,s,path⟩ := forward e r
    exact ⟨_,_,path,s,rfl⟩
  · intro _ _ st e _ path
    obtain ⟨r,rfl⟩ := back path
    exact ⟨e,r,st,rfl⟩
  · rintro _ _ ⟨_,_,_,rfl⟩ e; exact Scalar.stopped e

def control (m : Module) (d : Functions) (x : Scalar.Inputs) (w : World) :
    Invocation Control.Outcome :=
  let init := Control.State.run d.fn x [] [] d.body.body
  let edge := Control.Edge d.db w.mode
  { entry := Control.entry m.entry d.body x w
    results := fun o => ∃ n, Ground.Path edge init n (.stop o)
    observes := Control.Post (d.context m) w
    diverges := Infinite edge init }

theorem control_agrees (found : functions s m = some d)
    (ok : Control.validates (d.context m) = true) (x w) :
    Agrees m.image.code (control m d x w) := by
  obtain ⟨l,admitted,eq⟩ := functions_entry found
  have h := Control.refinement ok admitted
  simp only [Control.Definition.id,eq] at h
  obtain ⟨_,forward,back,inf⟩ := h x w
  refine ⟨?_,?_,?_,fun _ => inf⟩
  · rintro (bad|⟨o,n,path⟩)
    · exact False.elim bad
    exact promote (forward path).1 fun _ obs => ⟨o,⟨n,path⟩,obs⟩
  · rintro _ ⟨_,path⟩; exact (forward path).2
  · intro _ _ _ _ _ path
    obtain ⟨_,o,run,obs⟩ := back path
    exact ⟨o,⟨_,run⟩,obs⟩

def memory (q : Aggregate.Context) (id arity : Nat) (body : Aggregate.Flow)
    (x : Aggregate.Inputs) (w : World) : Invocation Aggregate.Outcome :=
  let init := Aggregate.State.run id x [] [] body
  let edge := Aggregate.Edge w.mode
  { entry := Aggregate.entry id arity x w
    results := fun o => ∃ n, Ground.Path edge init n (.stop o)
    observes := Aggregate.Post q w
    diverges := Infinite edge init
    defined := Aggregate.Defined w.mode init }

theorem memory_agrees (sim : Memory.Simulation q w R)
    (rel : R (.run id x [] [] t) (Aggregate.entry id arity x w)) :
    Agrees q.code (memory q id arity t x w) := by
  refine ⟨?_,?_,?_,Memory.divergence sim rel⟩
  · rintro (bad|⟨o,n,path⟩)
    · exact False.elim bad
    exact promote (Memory.total sim rel path) fun _ obs => ⟨o,⟨n,path⟩,obs⟩
  · rintro _ ⟨_,path⟩
    obtain ⟨_,_,run,last⟩ := Memory.reaches sim rel path
    exact ⟨_,_,run,sim.finish last⟩
  · intro live _ _ _ _ path
    obtain ⟨_,o,run,obs⟩ := Memory.reverse sim rel live path
    exact ⟨o,⟨_,run⟩,obs⟩

theorem aggregate_divergence {ls : Aggregate.Tables}
    (ok : Aggregate.validates (ls.context m) m.entry arity t = true)
    (x : Aggregate.Inputs) (w : World) (live : Aggregate.Defined w.mode (.run m.entry x [] [] t)) :
    Infinite (Aggregate.Edge w.mode) (.run m.entry x [] [] t) ↔
      Infinite (Wide m.image.code) (Aggregate.entry m.entry arity x w) :=
  Memory.divergence (Memory.aggregate _ _) (Aggregate.start ok x w) live

-- Reads exposes the invocation chosen by a downstream consumer. Both
-- readings of a scalar plan are available, including numbered traps.
inductive Reads (m : Module) : Plan → {α : Type} → Invocation α → Prop where
  | scalar : Reads m (.scalar f l d) (scalar m.entry f x w)
  | numbered : Reads m (.scalar f l d) (control m d x w)
  | control : Reads m (.control d) (control m d x w)
  | numeric : Reads m (.numeric f l) (numeric m.entry f x w)
  | aggregate : Reads m (.aggregate ls arity t) (memory (ls.context m) m.entry arity t x w)
  | indexed : Reads m (.indexed l) (memory (l.layout m).ctx m.entry l.arity l.body x w)

def Refines (m : Module) (plan : Plan) (p : Code) (roots : Config → Prop := fun _ => True) :=
  ∀ {α : Type} {a : Invocation α}, Reads m plan a → roots a.entry → Agrees p a

theorem refinement (binds : Binds s m plan) (ok : validates m plan = true) :
    Refines m plan m.image.code := by
  obtain ⟨r,found⟩ := binds
  intro α a read _
  cases r with
  | scalar =>
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,lay,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,fn,done⟩ := Option.bind_eq_some_iff.mp found
    cases done
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    have h := Scalar.forward left
    rw [Scalar.layout_entry lay] at h
    cases read with
    | scalar => exact scalar_agrees h _ _
    | numbered => exact control_agrees fn right _ _
  | control =>
    obtain ⟨_,fn,done⟩ := Option.bind_eq_some_iff.mp found
    cases done; cases read; exact control_agrees fn ok _ _
  | numeric =>
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,lay,done⟩ := Option.bind_eq_some_iff.mp found
    cases done; cases read
    have h := Numeric.refinement ok
    rw [Numeric.layout_entry lay] at h
    exact numeric_agrees h _ _
  | aggregate =>
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp found
    cases done; cases read
    exact memory_agrees (Memory.aggregate _ _) (Aggregate.start ok _ _)
  | integer | mixed =>
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp found
    cases done; cases read
    exact memory_agrees (Indexed.simulation _ _) (Indexed.start ok _ _)

def Original (s : Selection) (wire : Bytes) :=
  ∃ m plan, decodeModule wire = some m ∧ Binds s m plan ∧ Refines m plan m.image.code

theorem sound : Ground.Upon (Ground.Accepted stage) Original := by
  intro s wire ok
  obtain ⟨m,plan,decode,binds,yes⟩ := checked (accepted.mp ok)
  exact ⟨m,plan,decode,binds,refinement binds yes⟩

-- Both standalone consumers use the numbered reading for scalar plans.
-- A list of word widths supplies no Defined premise for aggregate memory.
def wordPlan (ws : List Nat) : Plan → Bool
  | .scalar _ _ d | .control d => decide (d.body.params.map (·.ty.width) = ws)
  | .numeric f _ => f.params.all (·.ty.scalar) && decide (f.params.map (·.ty.width) = ws)
  | .aggregate .. | .indexed .. => false

def checkWords (s : Selection) (wire : Bytes) (ws : List Nat) : Bool :=
  (decodeModule wire).any fun m =>
    routes.any fun r => (r matches .scalar | .control | .numeric) &&
      (recover s m r).any fun p => wordPlan ws p && validates m p

-- Select the ABI and prove refinement with the very same recovered plan.
theorem words_checked (ok : checkWords s wire ws = true) (read : decodeModule wire = some m) :
    stage s wire [] = true ∧
      ∃ p, Binds s m p ∧ Refines m p m.image.code ∧ wordPlan ws p = true := by
  unfold checkWords at ok
  rw [read,Option.any_some] at ok
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨p,found,pass⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp hit).2
  obtain ⟨abi,valid⟩ := Bool.and_eq_true_iff.mp pass
  have binds : Binds s m p := ⟨r,found⟩
  refine ⟨?_,p,binds,refinement binds valid,abi⟩
  exact Bool.and_eq_true_iff.mpr ⟨rfl,(Option.any_eq_true ..).mpr ⟨m,read,
    List.any_eq_true.mpr ⟨r,mem,(Option.any_eq_true ..).mpr ⟨p,found,valid⟩⟩⟩⟩

end Oath.Source.Compose
