import OathKernel.TemplateLogEnds
import OathKernel.Couplings
import OathKernel.Specialize

/- The fixed part of a producer: introduce a stronger coupling for a
   free parameter Q, and derive the ordinary contract from the stronger
   one. The variable definition of Q has not been installed yet. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def couplingPin : List Row := genericHeads.take 57 ++ [{op:=17,a:=0,b:=56,c:=1}]

theorem service_read : load couplingPin = some (goal serviceBase #[] 0 56 1) := by
  have e := append_read publicHeads_all
    (show readNodes serviceBase [{op:=17,a:=0,b:=56,c:=1}] =
      some (serviceBase,[{op:=17,a:=0,b:=56,c:=1}]) from rfl)
  unfold load
  change readNodes #[] couplingPin = _ at e
  rw [e]
  rfl

theorem generic_read : readNodes #[] genericHeads = some (genericBase,[]) := by
  have e := append_read publicHeads_all templateHeads_all
  rw [publicHeads,templateHeads,List.take_append_drop] at e
  exact e

theorem generic_private :
    readNodes serviceBase (genericHeads.drop 57) = some (genericBase,[]) := by
  exact templateHeads_all

theorem generic_small : Small (genericHeads.drop 57) ∧ Small genericSteps := by
  have h : decode (statement (genericHeads.drop 57)) = some (genericHeads.drop 57) := by
    decide +kernel
  have s : decode (statement genericSteps) = some genericSteps := by decide +kernel
  exact ⟨(framing.mp h).1,(framing.mp s).1⟩

def generated (o : Book) :=
  o.facts.size = 213 ∧ o.facts[209]? = some ⟨0,296,0⟩ ∧ o.facts[212]? = some ⟨296,56,0⟩

theorem fromEmpty {rs : List Row} {t : Table} {o : Book}
    (log : rs.foldlM (submit t #[]) emptyBook = some o) :
    rs.foldlM (submit t #[]) {} = some o := log

theorem final_facts : generated genericSteps504End :=
  ⟨genericSteps504Size,genericStepsFact209,genericStepsFact212⟩

theorem generic_replay :
    ∃ o, genericSteps.foldlM (submit genericBase #[]) {} = some o ∧ generated o :=
  ⟨genericSteps504End,fromEmpty genericSteps_all,final_facts⟩

def enforce (ω : Relations) (Q : Predicate) (z : Tree) :=
  z.left = z.right.left ∧ (ServiceCoupling ω Q → Q z)

theorem enforce_eq (ω : Relations) (Q : Predicate) : enforce ω Q = restrictCode (ω 0) Q := by
  unfold enforce restrictCode
  rw [propext (stable_iff ω Q)]

def GenericBody (ω : Relations) (Q R : Predicate) :=
  (∀ z, (R z → enforce ω Q z) ∧ (enforce ω Q z → R z)) ∧ ServiceCoupling ω R

theorem generic_body (ω : Relations) (ρ : Env) :
    (semantics genericHeads ω 295 ρ).2 = GenericBody ω (ρ.2 62) (ρ.2 63) := by
  rfl

theorem generic_size : genericBase.size = 298 := by
  rw [read_size generic_read]; rfl

variable {v : Table} {rs : List Row} {d : Den} {ω : Relations}

theorem generic_preserved (ext : readNodes genericBase rs = some (v,[])) :
    ∃ o, genericSteps.foldlM (submit v #[]) {} = some o ∧ generated o := by
  obtain ⟨_,m,_⟩ := read_extends (empty_model (fun _ _ => False)) generic_read
  have ren : Renames Maps.same.node genericBase v := unchanged m (node_mono ext)
    (fun _ h => keep_cell ext h) (fun _ _ => rfl)
  have room : Book.size {} + genericSteps.length ≤ 65536 := by decide +kernel
  obtain ⟨o,e,a,b,c⟩ := generic_replay
  obtain ⟨_,book,rel,ok,car⟩ := move_block ren m.ordered (fun _ _ => rfl) same_aligned
    (Carried.empty ..) room e
  rw [rel.identical] at ok
  exact ⟨book,ok,car.rows.symm.trans a,Saved.get car.facts b,Saved.get car.facts c⟩

theorem generic_readout (ext : readNodes genericBase rs = some (v,[])) (m : Model ω v d)
    (ρ : Env) : (d 295 ρ).2 = GenericBody ω (ρ.2 62) (ρ.2 63) := by
  have old := (interpret_model (empty_model ω) generic_read).1
  obtain ⟨u,n,same⟩ := read_extends old ext
  rw [model_unique m n,← same 295 (by rw [generic_size]; decide)]
  exact generic_body ..

end OathKernel
