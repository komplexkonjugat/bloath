import OathKernel.Specialize
import OathKernel.Queries

/- Exactly five expression rows name an arbitrary formula at slot k.
   The atom Q(x) and variable x are already available. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000

def defineAt (k i : Nat) : List Row :=
  [⟨12,57,i,0,0,0,0⟩, ⟨12,i,57,0,0,0,0⟩, ⟨10,k,k+1,0,0,0,0⟩,
   ⟨13,k+2,0,0,0,0,0⟩, ⟨19,k+3,62,0,0,0,0⟩]

structure Parameter (v : Table) (k i : Nat) : Prop where
  variableHead : hd v 2 = .var 0
  predicate : hd v 57 = .probe 2 62
  l : hd v k = .imp 57 i
  r : hd v (k+1) = .imp i 57
  pair : hd v (k+2) = .conj k (k+1)
  data : hd v (k+3) = .all (k+2) 0
  hide : hd v (k+4) = .hide (k+3) 62
  free : absent v i 62

variable {v t : Table} {rs ss : List Row} {k i : Nat} {ω : Relations} {d : Den}
    {F : Operator} {n : Nat}

theorem Parameter.checks (p : Parameter v k i) : defines v (k+4) = true := by
  simp [defines,p.hide,p.data,p.pair,p.l,p.r,p.predicate,p.variableHead,p.free]

theorem single_head {r : Row} (tag : r.op < 16 ∨ r.op = 18 ∨ r.op = 19)
    (sort : arity t r.expr) : readNodes t [r] = some (add t r.expr,[]) := by
  rw [readNodes,ite_eq_left tag,ite_eq_left sort]; rfl

theorem define_read (x : hd t 2 = .var 0) (a : hd t 57 = .probe 2 62)
    (f : formula t i) (free : absent t i 62) :
    ∃ v, readNodes t (defineAt t.size i) = some (v,[]) ∧ Parameter v t.size i := by
  let k := t.size
  let y := add t (.imp 57 i)
  let z := add y (.imp i 57)
  let g := add z (.conj k (k+1))
  let u := add g (.all (k+2) 0)
  let w := add u (.hide (k+3) 62)
  have atom : formula t 57 := by rw [formula,a]
  have b : readNodes t [⟨12,57,i,0,0,0,0⟩] = some (y,[]) :=
    single_head (.inl (of_decide_eq_true rfl)) (Bool.and_eq_true_iff.mpr ⟨atom,f⟩)
  have c : readNodes y [⟨12,i,57,0,0,0,0⟩] = some (z,[]) :=
    single_head (.inl (of_decide_eq_true rfl))
      (Bool.and_eq_true_iff.mpr ⟨formula_mono b f,formula_mono b atom⟩)
  have lhs : hd y k = .imp 57 i := by rw [hd]; exact congrArg Cell.head new_peek
  have rhs : hd z (k+1) = .imp i 57 := by
    rw [← show y.size = k+1 from Array.size_push _,hd,new_peek]
  have h : readNodes z [⟨10,k,k+1,0,0,0,0⟩] = some (g,[]) :=
    single_head (.inl (of_decide_eq_true rfl))
      (Bool.and_eq_true_iff.mpr ⟨show formula z k by rw [formula,head_mono c lhs],
        show formula z (k+1) by rw [formula,rhs]⟩)
  have both : hd g (k+2) = .conj k (k+1) := by
    rw [← show z.size = k+2 by simp [z,y,k,add],hd,new_peek]
  have j : readNodes g [⟨13,k+2,0,0,0,0,0⟩] = some (u,[]) :=
    single_head (.inl (of_decide_eq_true rfl))
      (Bool.and_eq_true_iff.mpr ⟨show formula g (k+2) by rw [formula,both],rfl⟩)
  have quant : hd u (k+3) = .all (k+2) 0 := by
    rw [← show g.size = k+3 by simp [g,z,y,k,add],hd,new_peek]
  have l : readNodes u [⟨19,k+3,62,0,0,0,0⟩] = some (w,[]) :=
    single_head (.inr (.inr rfl))
      (Bool.and_eq_true_iff.mpr ⟨show formula u (k+3) by rw [formula,quant],rfl⟩)
  have last : hd w (k+4) = .hide (k+3) 62 := by
    rw [← show u.size = k+4 by simp [u,g,z,y,k,add],hd,new_peek]
  have gl := append_read j l
  have zl := append_read h gl
  have yl := append_read c zl
  have tl := append_read b yl
  exact ⟨_,tl,head_mono tl x,head_mono tl a,head_mono yl lhs,head_mono zl rhs,
    head_mono gl both,head_mono l quant,last,by rw [absent,fr,keep_cell tl (formula_lt f)]; exact free⟩

theorem define_small (h : k+5 ≤ cap) (e : i < k) : Small (defineAt k i) := by
  have a : k+3 < 65536 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ 2) h)
  have b := Nat.lt_of_succ_lt a
  have c := Nat.lt_of_succ_lt b
  have d := Nat.lt_of_succ_lt c
  have f := Nat.lt_trans e d
  intro r hr
  simp only [defineAt,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp [Row.small,a,b,c,d,f]

theorem later_read (ext : readNodes t ss = some (v,[])) (m : Model ω v d)
    (old : ∃ e, Model ω t e) (typed : formula t i)
    (a : ∀ e, Model ω t e → ∀ ρ, (e i ρ).2 ↔ F (ω 0) (reg false ρ)) (ρ : Env) :
    (d i ρ).2 ↔ F (ω 0) (reg false ρ) := by
  obtain ⟨e,ok⟩ := old
  obtain ⟨u,new,same⟩ := read_extends ok ext
  rw [model_unique m new,← same i (formula_lt typed)]
  exact a _ ok _

theorem Parameter.read (p : Parameter v k i) (m : Model ω v d)
    (body : ∀ ρ, (d i ρ).2 ↔ F (ω 0) (reg false ρ)) (ρ : Env) :
    (d (k+3) ρ).2 ↔ ρ.2 62 = F (ω 0) := by
  simp only [m.atHead p.data,meaning,m.atHead p.pair,m.atHead p.l,m.atHead p.r,
    m.atHead p.predicate,m.atHead p.variableHead,body,← iff_iff_implies_and_implies]
  change (∀ x, ρ.2 62 x ↔ F (ω 0) x) ↔ _
  exact ⟨fun h => funext (fun z => propext (h z)),fun h x => by rw [h]⟩

end OathKernel
