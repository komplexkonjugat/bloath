import Oath.Source.Aggregate.Tables
import Oath.Source.Aggregate.Simulation

namespace Oath.Source.Aggregate
open BIR.Generic (World Wide Config Values)
open BIR.Generic.V31 (Module decodeModule)
set_option backward.match.sparseCases false

def initial (arity : Nat) : Store :=
  ⟨0,0,fun
    | .reg _ => none
    | .slot i => if i < arity then some (.input i) else none⟩

def actuals (arity : Nat) (x : Inputs) : Values
  | .reg _ => none
  | .slot i => if i < arity then some (x i) else none

def entry (id arity : Nat) (x : Inputs) (w : World) : Config :=
  (.run ⟨id,⟨0,0,actuals arity x⟩,[]⟩,w)

def validates (q : Context) (id arity : Nat) (t : Flow) : Bool :=
  walk q (min 2048 (q.code.length+1)) id [] (initial arity) [] [] t

theorem start {id : Nat} (ok : validates q id arity t = true) (x w) :
    Related q w (.run id x [] [] t) (entry id arity x w) := by
  refine .live (hs := []) (s := initial arity) (ss := []) (rs := []) (fs := [])
    (vs := actuals arity x) .nil ?_ .nil (fun _ m => nomatch m) ok
  intro i v read
  cases i with
  | reg => contradiction
  | slot i =>
    simp only [initial] at read
    split at read <;> try contradiction
    next lt => cases read; simp only [actuals,lt,ite_true,Value.eval]

-- Quantify over all finite paths, not a fuelled evaluation. In both
-- modes a terminating source execution forces every Wide execution
-- to terminate at the same return or first fault. Inputs are Datum
-- representations, including slices and nominal values. A malformed
-- input without a source transition supplies no termination premise.
def Refines (m : Module) (ls : Tables) (arity : Nat) (t : Flow) : Prop :=
  ∀ x w, let a := State.run m.entry x [] [] t
         let j := entry m.entry arity x w
         let q := ls.context m
         (∀ {n b}, Ground.Path (Edge w.mode) a n b →
           ∃ k u, Ground.Path (Wide m.image.code) j k u ∧ Related q w b u) ∧
         (∀ {n o}, Ground.Path (Edge w.mode) a n (.stop o) →
           Ground.Eventually (Ground.must (Wide m.image.code)) (Post q w o) j ∧
           ∃ k u, Ground.Path (Wide m.image.code) j k u ∧ Post q w o u) ∧
         (Defined w.mode a → ∀ {k st e u}, Ground.Path (Wide m.image.code) j k (.stop st e,u) →
           ∃ n o, Ground.Path (Edge w.mode) a n (.stop o) ∧ Post q w o (.stop st e,u))

theorem refinement {ls : Tables} {m : Module} (ok : validates (ls.context m) m.entry arity t = true) :
    Refines m ls arity t := by
  intro x w
  have rel := start ok x w
  refine ⟨forward rel,?_,fun live => every_stop rel live⟩
  intro n o p
  obtain ⟨k,u,path,r⟩ := forward rel p
  cases r with
  | done post => exact ⟨termination rel p,k,u,path,post⟩

def checkSourceModule (s : Selection) (m : Module) : Bool := Id.run do
  let some r := elaborateSource s | return false
  let some ls := tables s r.program m | return false
  let some db := source s r.program ls.layouts.names | return false
  let some f := db.lookup s.entry | return false
  return validates (ls.context m) m.entry f.params (startFlow db ls.callees f)

def check (s : Selection) (wire : Bytes) := (decodeModule wire).any (checkSourceModule s)

def LaidOut (s : Selection) (p : Source.Program) : Prop :=
  ∀ a ∈ p.types.zipIdx, layout s.target (p.types.take a.2) a.1.form = some a.1.plan

theorem offsets (ok : elaborateSource s = some r) : LaidOut s r.program := by
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,g,result⟩ := Option.bind_eq_some_iff.mp done
  cases result
  have pass := guarded g
  simp only [Source.Program.valid,validTypes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  exact fun a m => (pass.1.1.1.1.1.2 a m).2

theorem checked (ok : check s wire = true) :
    ∃ r m ls db f, elaborateSource s = some r ∧ decodeModule wire = some m ∧
      LaidOut s r.program ∧
      tables s r.program m = some ls ∧ source s r.program ls.layouts.names = some db ∧
      db.lookup s.entry = some f ∧
      validates (ls.context m) m.entry f.params (startFlow db ls.callees f) = true ∧
      Refines m ls f.params (startFlow db ls.callees f) := by
  obtain ⟨m,decode,pass⟩ := (Option.any_eq_true ..).mp ok
  simp only [checkSourceModule,Id.run] at pass
  split at pass <;> try contradiction
  next r src =>
    split at pass <;> try contradiction
    next ls tab =>
      split at pass <;> try contradiction
      next db data =>
        split at pass <;> try contradiction
        next f found => exact ⟨r,m,ls,db,f,src,decode,offsets src,tab,data,found,pass,refinement pass⟩

end Oath.Source.Aggregate
