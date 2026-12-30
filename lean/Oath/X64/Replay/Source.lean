import Oath.Source.Numeric.Refinement
import Oath.Source.Compose
import Oath.Ground.Composition

/- The native word ABI supplies one raw bit pattern per parameter. Keep
   the source observation (including the origin and terminal world) until
   the last projection to the two public return channels. -/
namespace Oath.X64.Replay
open Oath.BIR.Generic hiding Control
open Oath.Ground (Eventually must Path)
open Oath.Source (byIndex)
set_option backward.match.sparseCases false

abbrev Words := Nat → Nat

def world : World := {memory := .empty,mode := .frozen}

def values (widths : List Nat) (x : Words) : Values
  | .reg _ => none
  | .slot i => (byIndex widths i).map fun w => .word (x i % 2^w)

def start (id : Nat) (widths : List Nat) (x : Words) : Config :=
  (.run ⟨id,⟨0,0,values widths x⟩,[]⟩,world)

def Stopped (i : Config) := ∃ st e u, i = (.stop st e,u)

structure Model where
  post : Words → Config → Prop
  terminates : Words → Prop

-- Domain is fixed outside the validator. A refinement cannot remove a
-- calling pattern, even a pattern for which the source immediately traps.
structure Simulation (m : V31.Module) (widths : List Nat) (a : Model) : Prop where
  returns : ∀ x n j, Path (Wide m.image.code) (start m.entry widths x) n j →
    Stopped j → a.post x j
  progress : ∀ x, a.terminates x →
    Eventually (must (Wide m.image.code)) Stopped (start m.entry widths x)

structure SourceStage where
  check : Oath.Source.Selection → List Nat → List Nat → Bool
  denotes : Oath.Source.Selection → V31.Module → Model → Prop
  sound : ∀ {s wire widths m}, check s wire widths = true → V31.decodeModule wire = some m →
    ∃ a, denotes s m a ∧ Simulation m widths a

theorem eventually_map {T : Type} {t : T} {r : T → T → Prop} {p q : T → Prop}
    (f : ∀ i, p i → q i) (h : Eventually (must r) p t) : Eventually (must r) q t := by
  induction h with
  | done _ endp => exact .done _ (f _ endp)
  | step _ _ move _ ih => exact .step _ _ move ih

private theorem indexed (f : α → β) (xs : List α) (i : Nat) :
    byIndex (xs.map f) i = (byIndex xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with
    | zero => rfl
    | succ i => exact ih i

open Oath.Source hiding Path

def sizes (ps : List Scalar.Parameter) := ps.map (·.ty.width)

private theorem slots (ps : List Scalar.Parameter) (x : Words) :
    values (sizes ps) x = fun
      | .reg _ => none
      | .slot i => (byIndex ps i).map fun p => .word (x i % 2^p.ty.width) := by
  funext l
  cases l with
  | reg => rfl
  | slot i => simp only [values,sizes,indexed,Option.map_map]; rfl

def scalarModel (f : Scalar.Function) : Model :=
  ⟨fun x => Scalar.Post world (f.eval .frozen x),fun _ => True⟩

def scalar : SourceStage where
  check s wire widths := Scalar.check s wire &&
    (Scalar.source s).any fun f => decide (sizes f.params = widths)
  denotes s m a := ∃ f, Scalar.source s = some f ∧ a = scalarModel f ∧
    Scalar.Refines m.image.code m.entry f
  sound := by
    intro s wire widths m ok read
    obtain ⟨ok,abi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,_,_,src,dec,_,_,sim⟩ := Scalar.checked ok
    cases Option.some.inj (read.symm.trans dec)
    rw [src,Option.any_some] at abi
    cases of_decide_eq_true abi
    have eq (x) : start m.entry (sizes f.params) x = Scalar.entry m.entry f x world := by
      rw [start,slots]; rfl
    refine ⟨_,⟨f,src,rfl,sim⟩,?_,?_⟩
    · rintro x _ _ path ⟨_,_,_,rfl⟩
      rw [eq] at path
      exact (sim x world).2.2 path
    · intro x _
      rw [eq]
      exact eventually_map (by rintro _ ⟨_,_,_,_,rfl⟩; exact ⟨_,_,_,rfl⟩) (sim x world).1

def controlModel (q : Control.Context) (fn : Oath.Source.Symbol) (f : Control.Function) : Model :=
  let run := fun x n o => Path (Control.Edge q.db .frozen)
    (.run fn x [] [] f.body) n (.stop o)
  ⟨fun x j => ∃ n o, run x n o ∧ Control.Post q world o j,fun x => ∃ n o, run x n o⟩

def control : SourceStage where
  check s wire widths := Control.check s wire &&
    ((Control.source s).bind fun db => db.lookup s.entry).any fun f => decide (sizes f.params = widths)
  denotes s m a := ∃ db ls f, Control.source s = some db ∧ db.lookup s.entry = some f ∧
    Control.tables s db m = some ls ∧ a = controlModel ⟨m.image.code,db,ls⟩ s.entry f ∧
    Control.Refines ⟨m.image.code,db,ls⟩ s.entry m.entry f
  sound := by
    intro s wire widths m ok read
    obtain ⟨ok,abi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨db,_,ls,f,src,dec,tab,get,_,sim⟩ := Control.checked ok
    cases Option.some.inj (read.symm.trans dec)
    rw [src,Option.bind_some,get,Option.any_some] at abi
    cases of_decide_eq_true abi
    have eq (x) : start m.entry (sizes f.params) x = Control.entry m.entry f x world := by
      rw [start,slots]; rfl
    refine ⟨_,⟨db,ls,f,src,get,tab,rfl,sim⟩,?_,?_⟩
    · rintro x _ _ path ⟨_,_,_,rfl⟩
      rw [eq] at path
      exact (sim x world).2.2.1 path
    · rintro x ⟨_,_,path⟩
      rw [eq]
      exact eventually_map (by rintro _ ⟨_,_,rfl,_⟩; exact ⟨_,_,_,rfl⟩)
        ((sim x world).2.1 path).1

def lanes (x : Words) : Numeric.Inputs := fun i _ => x i

def numericModel (f : Numeric.Function) : Model :=
  ⟨fun x => Numeric.Post world (f.body.Runs .frozen {inputs := lanes x}),fun _ => True⟩

private theorem scalar_args (ps : List Numeric.Parameter) (x : Words)
    (ok : ps.all (·.ty.scalar) = true) (i : Nat) :
    values (ps.map (·.ty.width)) x (.slot i) =
      (byIndex ps i).map fun p => p.ty.input (lanes x i) := by
  rw [values,indexed]
  have mem {p} (hit : byIndex ps i = some p) : p ∈ ps := by
    clear ok
    induction ps generalizing i with
    | nil => contradiction
    | cons hd tl ih =>
      cases i with
      | zero => cases hit; exact .head _
      | succ i => exact .tail _ (ih i hit)
  cases hit : byIndex ps i with
  | none => rfl
  | some p =>
    have v := List.all_eq_true.mp ok p (mem hit)
    simp only [Option.map_some]
    cases h : p.ty <;> rw [h] at v <;> first | contradiction | rfl

def numeric : SourceStage where
  check s wire widths := Numeric.check s wire && (Numeric.source s).any fun f =>
    f.params.all (·.ty.scalar) && decide (f.params.map (·.ty.width) = widths)
  denotes s m a := ∃ f, Numeric.source s = some f ∧ a = numericModel f ∧
    Numeric.Refines m.image.code m.entry f
  sound := by
    intro s wire widths m ok read
    obtain ⟨ok,abi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,_,_,src,dec,_,_,sim⟩ := Numeric.checked ok
    cases Option.some.inj (read.symm.trans dec)
    rw [src,Option.any_some] at abi
    obtain ⟨word,same⟩ := Bool.and_eq_true_iff.mp abi
    cases of_decide_eq_true same
    have eq (x) : start m.entry (f.params.map (·.ty.width)) x =
        Numeric.entry m.entry f (lanes x) world := by
      unfold start Numeric.entry
      congr 4
      funext l
      cases l with
      | reg => rfl
      | slot i => exact scalar_args _ _ word i
    refine ⟨_,⟨f,src,rfl,sim⟩,?_,?_⟩
    · rintro x _ _ path ⟨_,_,_,rfl⟩
      rw [eq] at path
      obtain ⟨out,same⟩ := (sim (lanes x) world).2.2 path
      exact ⟨_,_,out,by rw [same]⟩
    · intro x _
      rw [eq]
      exact eventually_map (by rintro _ ⟨_,_,_,rfl⟩; exact ⟨_,_,_,rfl⟩) (sim (lanes x) world).1

-- The word ABI requires a result relation on every bit pattern. Use
-- the numbered reading even for a scalar plan. Aggregate and indexed
-- readings need a separate Defined proof and cannot pass this adapter.
private def wordPlan (ws : List Nat) : Compose.Plan → Bool
  | .scalar _ _ d | .control d => decide (sizes d.body.params = ws)
  | .numeric f _ => f.params.all (·.ty.scalar) && decide (f.params.map (·.ty.width) = ws)
  | _ => false

private def invocation {α : Type} (a : Words → Compose.Invocation α) : Model :=
  ⟨fun x => (a x).post,fun x => (a x).finite ∨ ∃ o, (a x).results o⟩

private theorem simulate {α : Type} {m : V31.Module} {ws : List Nat}
    {a : Words → Compose.Invocation α}
    (agree : ∀ x, Compose.Agrees m.image.code (a x))
    (entry : ∀ x, start m.entry ws x = (a x).entry)
    (live : ∀ x, (a x).defined)
    (stop : ∀ x j, (a x).post j → Stopped j) :
    Simulation m ws (invocation a) := by
  constructor
  · rintro x _ _ path ⟨_,_,_,rfl⟩
    rw [entry] at path
    exact (agree x).backward (live x) path
  · intro x done
    rw [entry]
    exact eventually_map (stop x) ((agree x).termination done)

def Composed (s : Selection) (m : V31.Module) (a : Model) : Prop :=
  ∃ plan, Compose.Binds s m plan ∧ Compose.Refines m plan m.image.code ∧
    match plan with
    | .scalar _ _ d | .control d => a = invocation (fun x => Compose.control m d x world)
    | .numeric f _ => a = invocation (fun x => Compose.numeric m.entry f (lanes x) world)
    | _ => False

def checkCompose (s : Selection) (wire ws : List Nat) :=
  (V31.decodeModule wire).any fun m =>
    Compose.routes.any fun r => (Compose.recover s m r).any fun p =>
      wordPlan ws p && Compose.validates m p

theorem composed_sound (ok : checkCompose s wire ws = true) (read : V31.decodeModule wire = some m) :
    Compose.stage s wire [] = true ∧ ∃ a, Composed s m a ∧ Simulation m ws a := by
  unfold checkCompose at ok
  rw [read,Option.any_some] at ok
  obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨p,found,pass⟩ := (Option.any_eq_true ..).mp hit
  obtain ⟨abi,valid⟩ := Bool.and_eq_true_iff.mp pass
  have binds : Compose.Binds s m p := ⟨r,found⟩
  have refines : Compose.Refines m p m.image.code := Compose.refinement binds valid
  constructor
  · exact Bool.and_eq_true_iff.mpr ⟨rfl,(Option.any_eq_true ..).mpr ⟨m,read,
      List.any_eq_true.mpr ⟨r,mem,(Option.any_eq_true ..).mpr ⟨p,found,valid⟩⟩⟩⟩
  · cases p with
    | scalar _ _ d | control d =>
      cases of_decide_eq_true (show decide (sizes d.body.params = ws) = true from abi)
      refine ⟨_,⟨_,binds,refines,rfl⟩,simulate (a := fun x => Compose.control m d x world)
        (fun _ => refines (by constructor) trivial) ?_ (fun _ => trivial) ?_⟩
      · intro x; rw [start,slots]; rfl
      · rintro _ _ ⟨_,_,_,_,rfl,_⟩; exact ⟨_,_,_,rfl⟩
    | numeric f l =>
      obtain ⟨word,same⟩ := Bool.and_eq_true_iff.mp abi
      cases of_decide_eq_true same
      refine ⟨_,⟨_,binds,refines,rfl⟩,simulate
        (a := fun x => Compose.numeric m.entry f (lanes x) world)
        (fun _ => refines .numeric trivial) ?_ (fun _ => trivial) ?_⟩
      · intro x
        unfold start Compose.numeric Numeric.entry
        dsimp only
        congr 4
        funext i
        cases i with
        | reg => rfl
        | slot i => exact scalar_args _ _ word i
      · rintro _ _ ⟨_,_,_,rfl⟩; exact ⟨_,_,_,rfl⟩
    | aggregate | indexed => contradiction

def composed : SourceStage where
  check := checkCompose
  denotes := Composed
  sound ok read := (composed_sound ok read).2

end Oath.X64.Replay
