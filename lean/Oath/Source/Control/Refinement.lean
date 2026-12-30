import Oath.Source.Control.Paths

namespace Oath.Source.Control
open Scalar (Value Inputs)
open BIR.Generic (World Config Wide)
open Ground (Eventually must)
set_option backward.match.sparseCases false

def entry (id : Nat) (f : Function) (x : Inputs) (w : World) : Config :=
  let args : BIR.Generic.Values := fun
    | .reg _ => none
    | .slot i => (byIndex f.params i).map fun a => .word (x i % 2^a.ty.width)
  (.run ⟨id,⟨0,0,args⟩,[]⟩,w)

theorem start (ok : validates q = true) (a : Admitted q d) (x w) :
    Related q w (.run d.fn x [] [] d.f.body) (entry d.id d.f x w) := by
  refine .live (d := d) (hs := []) (s := initial d.f.params) (facts := []) (ss := [])
    (vs := fun
      | .reg _ => none
      | .slot i => (byIndex d.f.params i).map fun p => .word (x i % 2^p.ty.width))
    a .nil ?_ (fun _ _ m => nomatch m) .nil (entry_checked ok a)
  intro j v read
  cases j with
  | reg => contradiction
  | slot i =>
    obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp read
    simp only [h,Option.map_some,Value.eval]

-- Every finite source prefix has a matching target prefix. A terminating
-- prefix forces termination with the same observation on every Wide
-- execution. Conversely, every Wide stop has a source execution, and
-- infinite runs exist on exactly the same inputs.
def Refines (q : Context) (fn : Symbol) (id : Nat) (f : Function) : Prop :=
  ∀ x w, let a := State.run fn x [] [] f.body
         let i := entry id f x w
         let src := Edge q.db w.mode
         let bir := Wide q.code
         (∀ {n b}, Ground.Path src a n b → ∃ m j, Ground.Path bir i m j ∧ Related q w b j) ∧
         (∀ {n o}, Ground.Path src a n (.stop o) →
           Eventually (must bir) (Post q w o) i ∧ ∃ m j, Ground.Path bir i m j ∧ Post q w o j) ∧
         (∀ {m st e u}, Ground.Path bir i m (.stop st e,u) →
           ∃ n o, Ground.Path src a n (.stop o) ∧ Post q w o (.stop st e,u)) ∧
         (Infinite src a ↔ Infinite bir i)

theorem refinement (ok : validates q = true) (a : Admitted q d) : Refines q d.fn d.id d.f := by
  intro x w
  have rel := start ok a x w
  refine ⟨forward ok rel,?_,every_stop ok rel,divergence ok rel⟩
  intro n o p
  obtain ⟨m,j,path,r⟩ := forward ok rel p
  cases r with
  | done post => exact ⟨termination ok rel p,m,j,path,post⟩

theorem checked (ok : check s wire = true) :
    ∃ db m ls f, source s = some db ∧ BIR.Generic.V31.decodeModule wire = some m ∧
      tables s db m = some ls ∧ db.lookup s.entry = some f ∧
      validates ⟨m.image.code,db,ls⟩ = true ∧ Refines ⟨m.image.code,db,ls⟩ s.entry m.entry f := by
  cases src : source s with
  | none => simp [check,src] at ok
  | some db =>
    cases dec : BIR.Generic.V31.decodeModule wire with
    | none => simp [check,src,dec] at ok
    | some m =>
      cases tab : tables s db m with
      | none => simp [check,src,dec,tab] at ok
      | some ls =>
        cases look : ls.lookup s.entry with
        | none => simp [check,src,dec,tab,look] at ok
        | some l =>
          simp only [check,Id.run,src,dec,tab,look] at ok
          obtain ⟨first,pass⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨has,id⟩ := Bool.and_eq_true_iff.mp first
          obtain ⟨f,get⟩ := Option.isSome_iff_exists.mp has
          have idEq := Nat.eq_of_beq_eq_true id
          have h := refinement (d := ⟨s.entry,f,l⟩) pass ⟨get,look⟩
          simp only [Definition.id,idEq] at h
          exact ⟨db,m,ls,f,rfl,rfl,tab,get,pass,h⟩

end Oath.Source.Control
