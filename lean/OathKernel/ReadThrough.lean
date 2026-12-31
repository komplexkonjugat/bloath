import OathKernel.WitnessRank

/- A catalogue can be relocated intact, with its own local binders
   and all of its sharing. Seven rows will use the relocated root. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {v t w : Table} {rs ss : List Row} {k i j : Nat} {ω : Relations}
  {d e : Den} {g : IndexMap} {h : Head}

theorem renamed_meaning (g : IndexMap) (p : before k h)
    (agree : ∀ i, i < k → e (g.atIndex i) = d i) :
    meaning ω e (h.rename g) = meaning ω d h := by
  funext ρ
  cases h <;> simp only [Head.rename,meaning,before] at *
  case left | right | atom | probe | hide | all | ex => rw [agree _ p]
  case fork | eq | conj | disj | imp => rw [agree _ p.1,agree _ p.2]
  case sel | fold => rw [agree _ p.1,agree _ p.2.1,agree _ p.2.2]

theorem Renames.read (a : Renames g t v) (src : Model ω t d) (dst : Model ω v e)
    (lt : i < t.size) : e (g.atIndex i) = d i := by
  suffices ∀ k j, j < k → j < t.size → e (g.atIndex j) = d j from this _ _ lt lt
  intro k
  induction k with
  | zero => intro j h; exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro j b l
    rw [dst.eval,a.head _ l,src.eval]
    exact renamed_meaning _ (src.ordered j)
      (fun r h => ih _ (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ b)) (Nat.lt_trans h l))

theorem Renames.extend (a : Renames g t v) (u : readNodes v rs = some (w,[])) :
    Renames g t w := by
  constructor <;> intro i l
  · exact Nat.lt_of_lt_of_le (a.bound i l) (node_mono u)
  · rw [hd,keep_cell u (a.bound i l)]; exact a.head _ l
  · rw [fv,keep_cell u (a.bound i l)]; exact a.vars _ l
  · rw [fr,keep_cell u (a.bound i l)]; exact a.rels _ l

abbrev FormulaMeaning := Relations → Env → Prop

structure AtNode (t : Table) (i : Nat) (P : FormulaMeaning) : Prop where
  typed : formula t i
  free : absent t i 62
  reads : ∀ {w xs}, readNodes t xs = some (w,[]) → ∀ {ω d}, Model ω w d →
    ∀ ρ, (d i ρ).2 ↔ P ω ρ

variable {P Q : FormulaMeaning} {r : Row}

theorem AtNode.more (p : AtNode t i P) (u : readNodes t rs = some (v,[])) : AtNode v i P :=
  ⟨formula_mono u p.typed,by rw [absent,fr,keep_cell u (formula_lt p.typed)]; exact p.free,
    fun last => p.reads (append_read u last)⟩

theorem AtNode.congr (p : AtNode t i P) (e : ∀ ω ρ, P ω ρ ↔ Q ω ρ) : AtNode t i Q :=
  ⟨p.typed,p.free,fun {_ _} u {_ _} m ρ => (p.reads u m ρ).trans (e _ _)⟩

theorem AtNode.create (tag : r.op < 16) (ok : arity t r.expr)
    (typed : ∀ w i, hd w i = r.expr → formula w i)
    (clean : hit (relMask t r.expr) 62 = false)
    (den : ∀ {w xs}, readNodes t xs = some (w,[]) → ∀ {ω d}, Model ω w d →
      ∀ ρ, (meaning ω d r.expr ρ).2 ↔ P ω ρ) :
    ∃ v, readNodes t [r] = some (v,[]) ∧ AtNode v t.size P := by
  have read := single_head (.inl tag) ok
  have a : hd (add t r.expr) t.size = r.expr := by rw [hd,new_peek]
  have good : r.expr ≠ .bad := by intro e; rw [e] at ok; contradiction
  refine ⟨_,read,typed _ _ a,by rw [absent,fr,new_peek]; exact clean,?_⟩
  intro w xs h ω d m ρ
  rw [m.atHead (head_mono h a good)]
  exact den (append_read read h) m _

theorem AtNode.imp (a : AtNode t i P) (b : AtNode t j Q) :
    ∃ v, readNodes t [⟨12,i,j,0,0,0,0⟩] = some (v,[]) ∧
      AtNode v t.size (fun ω ρ => P ω ρ → Q ω ρ) := by
  refine AtNode.create (of_decide_eq_true rfl) (Bool.and_eq_true_iff.mpr ⟨a.typed,b.typed⟩)
    (fun _ _ h => by rw [formula,h]; rfl) ?_ ?_
  · exact (hit_union ..).trans (Bool.or_eq_false_iff.mpr ⟨a.free,b.free⟩)
  intro w xs u ω d m ρ
  exact imp_congr (a.reads u m _) (b.reads u m _)

theorem AtNode.or (a : AtNode t i P) (b : AtNode t j Q) :
    ∃ v, readNodes t [⟨11,i,j,0,0,0,0⟩] = some (v,[]) ∧
      AtNode v t.size (fun ω ρ => P ω ρ ∨ Q ω ρ) := by
  refine AtNode.create (of_decide_eq_true rfl) (Bool.and_eq_true_iff.mpr ⟨a.typed,b.typed⟩)
    (fun _ _ h => by rw [formula,h]; rfl) ?_ ?_
  · exact (hit_union ..).trans (Bool.or_eq_false_iff.mpr ⟨a.free,b.free⟩)
  intro w xs u ω d m ρ
  exact or_congr (a.reads u m _) (b.reads u m _)

theorem AtNode.and (a : AtNode t i P) (b : AtNode t j Q) :
    ∃ v, readNodes t [⟨10,i,j,0,0,0,0⟩] = some (v,[]) ∧
      AtNode v t.size (fun ω ρ => P ω ρ ∧ Q ω ρ) := by
  refine AtNode.create (of_decide_eq_true rfl) (Bool.and_eq_true_iff.mpr ⟨a.typed,b.typed⟩)
    (fun _ _ h => by rw [formula,h]; rfl) ?_ ?_
  · exact (hit_union ..).trans (Bool.or_eq_false_iff.mpr ⟨a.free,b.free⟩)
  intro w xs u ω d m ρ
  exact and_congr (a.reads u m _) (b.reads u m _)

theorem AtNode.all (a : AtNode t i P) (le : j < 64) :
    ∃ v, readNodes t [⟨13,i,j,0,0,0,0⟩] = some (v,[]) ∧
      AtNode v t.size (fun ω ρ => ∀ x, P ω (set ρ j x)) := by
  refine AtNode.create (of_decide_eq_true rfl)
    (Bool.and_eq_true_iff.mpr ⟨a.typed,decide_eq_true le⟩)
    (fun _ _ h => by rw [formula,h]; rfl) a.free ?_
  intro w xs u ω d m ρ
  exact forall_congr' (fun x => a.reads u m (set ρ j x))

def inputBase := ((readNodes genericBase inputHeads).getD (#[],[])).1

theorem input_read : readNodes genericBase inputHeads = some (inputBase,[]) := by rfl

theorem input_size : inputBase.size = 318 := by rw [read_size input_read,generic_size]; rfl

theorem input_small : Small inputHeads :=
  (framing.mp (show decode (statement inputHeads) = some inputHeads from by decide +kernel)).1

theorem input_at (f : formula inputBase i) (fr : absent inputBase i 62)
    (e : ∀ ω ρ, (semantics (genericHeads ++ inputHeads) ω i ρ).2 = P ω ρ) :
    AtNode inputBase i P := by
  refine ⟨f,fr,?_⟩
  intro w xs u ω d m ρ
  obtain ⟨v,a,b⟩ := read_extends (interpret_model (empty_model ω)
    (append_read generic_read input_read)).1 u
  rw [model_unique m a,← b i (formula_lt f)]
  exact Iff.of_eq (e ω ρ)

theorem input_ready :
    AtNode inputBase 307 (fun _ ρ => ρ.1 1 = .fork (ρ.1 0).right.right.right
      (sampleState (ρ.1 0).right.right.right)) ∧
    AtNode inputBase 308 (fun _ ρ => ρ.1 0 = ρ.1 1) ∧
    AtNode inputBase 311 (fun _ ρ => (ρ.1 0).left = (ρ.1 0).right.left) ∧
    AtNode inputBase 316 (fun _ ρ => permitted (ρ.1 0)) ∧
    AtNode inputBase 317 (fun _ _ => False) :=
  ⟨input_at rfl rfl (fun _ _ => rfl),input_at rfl rfl (fun _ _ => rfl),
    input_at rfl rfl (fun _ _ => rfl),input_at rfl rfl (fun _ _ => rfl),
    input_at rfl rfl (fun _ _ => rfl)⟩

end OathKernel
