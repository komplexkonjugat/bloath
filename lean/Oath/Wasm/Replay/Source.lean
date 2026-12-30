import Oath.Source
import Oath.Wasm.Registers
import Oath.Ground.Composition

/- The consumer chooses the word ABI, including unused parameters.
   At each boundary retain the whole stopped configuration: origin,
   caller, exit, mode and final world. The target relation below can
   then project exactly the observations of the chosen Wasm ABI. -/
namespace Oath.Wasm.Replay
open BIR.Generic (Code Config World Wide Visits Paired)
open Oath.Source (byIndex Selection)
open Oath.Source.Scalar (Parameter)
abbrev Image := BIR.Generic.V31.Module
set_option backward.match.sparseCases false

structure Call where
  words : List Nat
  mode : BIR.Mode

def Call.get (c : Call) (i : Nat) := (lookup c.words i).getD 0
def Call.world (c : Call) : World := {memory := .empty,mode := c.mode}
def Call.start (c : Call) (id : Nat) : Config :=
  (.run ⟨id,⟨0,0,Structural.input c.words⟩,[]⟩,c.world)

def Fits (ws ns : List Nat) := Paired (fun w n => n < 2^64 ∧ n < 2^w) ws ns
def Stopped (j : Config) := ∃ st e w, j = (.stop st e,w)

abbrev Meaning := Ground.Spec Call Config
def source (ws : List Nat) (post : Call → Config → Prop) (defined : Call → Prop := fun _ => True) :
    Meaning := ⟨fun c => Fits ws c.words ∧ defined c,post⟩

def bir (ws : List Nat) (id : Nat) (p : Code) : Meaning :=
  ⟨fun c => Fits ws c.words,fun c j => Visits (Wide p) (c.start id) j ∧ Stopped j⟩

structure SourceStage where
  check : Selection → Bytes → List Nat → Bool
  denotes : Selection → Image → List Nat → Meaning → Prop
  sound : ∀ {s wire ws m}, check s wire ws → BIR.Generic.V31.decodeModule wire = some m →
    ∃ a, denotes s m ws a ∧ Ground.Refines a (bir ws m.entry m.image.code)

theorem visited {r : Config → Config → Prop} (path : Ground.Path r i n j) : Visits r i j := by
  induction path with
  | nil => exact .start
  | more _ e ih => exact .step ih e

theorem simulate {m : Image} {ws : List Nat} {post : Call → Config → Prop}
    {defined : Call → Prop}
    (run : ∀ c : Call, Fits ws c.words → defined c → ∀ {n st e u},
      Ground.Path (Wide m.image.code) (c.start m.entry) n (.stop st e,u) → post c (.stop st e,u)) :
    Ground.Refines (source ws post defined) (bir ws m.entry m.image.code) := by
  intro c h
  refine ⟨h.1,?_⟩
  rintro _ ⟨v,_,_,_,rfl⟩
  have path {j} (seen : Visits (Wide m.image.code) (c.start m.entry) j) :
      ∃ n, Ground.Path (Wide m.image.code) (c.start m.entry) n j := by
    induction seen with
    | start => exact ⟨_,.nil⟩
    | step _ e ih => obtain ⟨_,before⟩ := ih; exact ⟨_,.more before e⟩
  obtain ⟨_,p⟩ := path v
  exact run c h.1 h.2 p

theorem Fits.slot {c : Call} (h : Fits ws c.words) (i : Nat) :
    (lookup c.words i).map BIR.Generic.Datum.word =
      (byIndex ws i).map (fun w => .word (c.get i % 2^w)) := by
  unfold Call.get
  generalize c.words = ns at *
  induction h generalizing i with
  | nil => rfl
  | cons a _ ih =>
    cases i with
    | zero => simp only [lookup,byIndex,Option.map_some,Option.getD_some,Nat.mod_eq_of_lt a.2]
    | succ i => exact ih i

private theorem indexed (f : α → β) (xs : List α) (i : Nat) :
    byIndex (xs.map f) i = (byIndex xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with
    | zero => rfl
    | succ i => exact ih i

def widths (ps : List Parameter) := ps.map (·.ty.width)

theorem slots (ps : List Parameter) (c : Call) (ok : Fits (widths ps) c.words) :
    Structural.input c.words = fun
      | .reg _ => none
      | .slot i => (byIndex ps i).map fun p => .word (c.get i % 2^p.ty.width) := by
  funext l
  cases l with
  | reg => rfl
  | slot i => rw [Structural.input,ok.slot i,widths,indexed,Option.map_map]; rfl

def scalarModel (ws : List Nat) (f : Source.Scalar.Function) :=
  source ws fun c => Source.Scalar.Post c.world (f.eval c.mode c.get)

def scalar : SourceStage where
  check s wire ws := Source.Scalar.check s wire &&
    (Source.Scalar.source s).any fun f => decide (widths f.params = ws)
  denotes s _ ws a := ∃ f, Source.Scalar.source s = some f ∧ widths f.params = ws ∧
    a = scalarModel ws f
  sound := by
    intro s wire ws m ok read
    obtain ⟨yes,abi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,_,_,src,dec,_,_,sim⟩ := Source.Scalar.checked yes
    cases Option.some.inj (read.symm.trans dec)
    rw [src,Option.any_some] at abi
    cases of_decide_eq_true abi
    refine ⟨_,⟨f,src,rfl,rfl⟩,simulate ?_⟩
    intro c args _ n st e u path
    rw [Call.start,slots _ _ args] at path
    exact (sim c.get c.world).2.2 path

def controlModel (ws : List Nat) (q : Source.Control.Context) (fn : Source.Symbol)
    (f : Source.Control.Function) :=
  source ws fun c j => ∃ n o, Ground.Path (Source.Control.Edge q.db c.mode)
    (.run fn c.get [] [] f.body) n (.stop o) ∧ Source.Control.Post q c.world o j

def control : SourceStage where
  check s wire ws := Source.Control.check s wire &&
    ((Source.Control.source s).bind fun db => db.lookup s.entry).any fun f => decide (widths f.params = ws)
  denotes s m ws a := ∃ db ls f, Source.Control.source s = some db ∧ db.lookup s.entry = some f ∧
    Source.Control.tables s db m = some ls ∧ widths f.params = ws ∧
    a = controlModel ws ⟨m.image.code,db,ls⟩ s.entry f
  sound := by
    intro s wire ws m ok read
    obtain ⟨yes,abi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨db,_,ls,f,src,dec,tab,get,_,sim⟩ := Source.Control.checked yes
    cases Option.some.inj (read.symm.trans dec)
    rw [src,Option.bind_some,get,Option.any_some] at abi
    cases of_decide_eq_true abi
    refine ⟨_,⟨db,ls,f,src,get,tab,rfl,rfl⟩,simulate ?_⟩
    intro c args _ n st e u path
    rw [Call.start,slots _ _ args] at path
    exact (sim c.get c.world).2.2.1 path

def Call.lanes (c : Call) : Source.Numeric.Inputs := fun i _ => c.get i

theorem numeric_slots (f : Source.Numeric.Function) (c : Call)
    (args : Fits (f.params.map (·.ty.width)) c.words) (ok : f.params.all (·.ty.scalar)) :
    Structural.input c.words = Source.Numeric.arguments f c.lanes := by
  funext l
  cases l with
  | reg => rfl
  | slot i =>
    rw [Structural.input,args.slot i,indexed,Source.Numeric.arguments]
    have mem {ps : List Source.Numeric.Parameter} {i p} (hit : byIndex ps i = some p) : p ∈ ps := by
      induction ps generalizing i with
      | nil => contradiction
      | cons hd tl ih =>
        cases i with
        | zero => cases hit; exact .head _
        | succ i => exact .tail _ (ih hit)
    cases hit : byIndex f.params i with
    | none => rfl
    | some p =>
      have v := List.all_eq_true.mp ok p (mem hit)
      simp only [Option.map_some]
      cases h : p.ty <;> rw [h] at v <;> first | contradiction | rfl

def numericModel (ws : List Nat) (f : Source.Numeric.Function) :=
  source ws fun c => Source.Numeric.Post c.world (f.body.Runs c.mode {inputs := c.lanes})

def numeric : SourceStage where
  check s wire ws := Source.Numeric.check s wire && (Source.Numeric.source s).any fun f =>
    f.params.all (·.ty.scalar) && decide (f.params.map (·.ty.width) = ws)
  denotes s _ ws a := ∃ f, Source.Numeric.source s = some f ∧ f.params.map (·.ty.width) = ws ∧
    a = numericModel ws f
  sound := by
    intro s wire ws m ok read
    obtain ⟨yes,abi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,_,_,src,dec,_,_,sim⟩ := Source.Numeric.checked yes
    cases Option.some.inj (read.symm.trans dec)
    rw [src,Option.any_some] at abi
    obtain ⟨word,same⟩ := Bool.and_eq_true_iff.mp abi
    cases of_decide_eq_true same
    refine ⟨_,⟨f,src,rfl,rfl⟩,simulate ?_⟩
    intro c args _ n st e u path
    rw [Call.start,numeric_slots _ _ args word] at path
    obtain ⟨out,same⟩ := (sim c.lanes c.world).2.2 path
    exact ⟨_,_,out,by rw [same]⟩

-- Only word parameters cross the public ABI. Aggregate locals, calls
-- and their layouts are checked by the aggregate stage. Retain its
-- source definedness premise, without assuming any target execution.
def Call.data (c : Call) : Source.Aggregate.Inputs := fun i => .word (c.get i)

theorem aggregate_slots (c : Call) :
    Structural.input c.words = Source.Aggregate.actuals c.words.length c.data := by
  have present (ns : List Nat) (i : Nat) :
      lookup ns i = if i < ns.length then some ((lookup ns i).getD 0) else none := by
    induction ns generalizing i with
    | nil => simp [lookup]
    | cons hd tl ih =>
      cases i with
      | zero => rfl
      | succ i => simpa only [lookup,List.length_cons,Nat.succ_lt_succ_iff] using ih i
  funext l
  cases l with
  | reg => rfl
  | slot i =>
    rw [Structural.input,Source.Aggregate.actuals,present]
    split <;> rfl

open Source.Aggregate (elaborateSource tables startFlow)
def arity (s : Selection) (m : Image) : Option Nat := do
  let r ← elaborateSource s
  let ls ← tables s r.program m
  let db ← Source.Aggregate.source s r.program ls.layouts.names
  return (← db.lookup s.entry).params

def aggregateModel (ws : List Nat) (m : Image) (ls : Source.Aggregate.Tables)
    (t : Source.Aggregate.Flow) :=
  let initial := fun c : Call => Source.Aggregate.State.run m.entry c.data [] [] t
  source ws (fun c j => ∃ n o, Ground.Path (Source.Aggregate.Edge c.mode) (initial c) n (.stop o) ∧
    Source.Aggregate.Post (ls.context m) c.world o j)
    (fun c => Source.Aggregate.Defined c.mode (initial c))

def aggregate : SourceStage where
  check s wire ws := Source.Aggregate.check s wire &&
    (BIR.Generic.V31.decodeModule wire).any fun m => decide (arity s m = some ws.length)
  denotes s m ws a := ∃ r ls db f, elaborateSource s = some r ∧ Source.Aggregate.LaidOut s r.program ∧
    tables s r.program m = some ls ∧ Source.Aggregate.source s r.program ls.layouts.names = some db ∧
    db.lookup s.entry = some f ∧ f.params = ws.length ∧
    a = aggregateModel ws m ls (startFlow db ls.callees f)
  sound := by
    intro s wire ws m ok read
    obtain ⟨yes,abi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨r,_,ls,db,f,src,dec,layout,tab,data,get,_,sim⟩ := Source.Aggregate.checked yes
    cases Option.some.inj (read.symm.trans dec)
    simp only [read,Option.any_some,arity,src,tab,data,get,bind,Option.bind,pure,
      decide_eq_true_eq,Option.some.injEq] at abi
    refine ⟨_,⟨r,ls,db,f,src,layout,tab,data,get,abi,rfl⟩,simulate ?_⟩
    intro c args live n st e u path
    rw [Call.start,aggregate_slots,← Paired.length_eq args,← abi] at path
    exact (sim c.data c.world).2.2 live path

def stage : String → Option SourceStage
  | "scalar" => some scalar
  | "control" => some control
  | "numeric" => some numeric
  | "aggregate" => some aggregate
  | _ => none

open Oath.Source

-- Use numbered control outcomes even for scalar plans. The word ABI
-- supplies neither slice layouts nor a definedness proof for memory.
private def wordPlan (ws : List Nat) : Compose.Plan → Bool
  | .scalar _ _ d | .control d => decide (widths d.body.params = ws)
  | .numeric f _ => f.params.all (·.ty.scalar) && decide (f.params.map (·.ty.width) = ws)
  | _ => false

def checkCompose (s : Selection) (wire ws : Bytes) :=
  (BIR.Generic.V31.decodeModule wire).any fun m =>
    Compose.routes.any fun r => (Compose.recover s m r).any fun p =>
      wordPlan ws p && Compose.validates m p

def Composed (s : Selection) (m : Image) (ws : List Nat) (a : Meaning) : Prop :=
  ∃ plan, Compose.Binds s m plan ∧ Compose.Refines m plan m.image.code ∧
    match plan with
    | .scalar _ _ d | .control d =>
      a = source ws fun c => (Compose.control m d c.get c.world).post
    | .numeric f _ =>
      a = source ws fun c => (Compose.numeric m.entry f c.lanes c.world).post
    | _ => False

theorem composed_sound (ok : checkCompose s wire ws = true)
    (read : BIR.Generic.V31.decodeModule wire = some m) :
    Compose.stage s wire [] = true ∧
      ∃ a, Composed s m ws a ∧ Ground.Refines a (bir ws m.entry m.image.code) := by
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
      cases of_decide_eq_true (show decide (widths d.body.params = ws) = true from abi)
      refine ⟨_,⟨_,binds,refines,rfl⟩,simulate ?_⟩
      intro c args _ n st e u path
      rw [Call.start,slots _ _ args] at path
      exact (refines (a := Compose.control m d c.get c.world) (by constructor) trivial).backward
        trivial path
    | numeric f l =>
      obtain ⟨word,same⟩ := Bool.and_eq_true_iff.mp abi
      cases of_decide_eq_true same
      refine ⟨_,⟨_,binds,refines,rfl⟩,simulate ?_⟩
      intro c args _ n st e u path
      rw [Call.start,numeric_slots _ _ args word] at path
      exact (refines (a := Compose.numeric m.entry f c.lanes c.world) .numeric trivial).backward
        trivial path
    | aggregate | indexed => contradiction

def composed : SourceStage where
  check := checkCompose
  denotes := Composed
  sound ok read := (composed_sound ok read).2

end Oath.Wasm.Replay
