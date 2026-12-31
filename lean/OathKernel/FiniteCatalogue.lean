import OathKernel.ReadThrough

/- A diagonal construction with a fixed wire overhead. A catalogue is
   an ordinary formula whose input is a pair (code, snapshot). The new
   proof mentions the catalogue once, even if it is itself a DAG. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def opposite (C : Operator) (p : Predicate) :=
  admitState (fun c => ¬catalogued C p c (sampleState c))

variable {C : Operator} {u : List Nat} {t v : Table} {rs ss : List Row} {k i : Nat}

theorem opposite_valid (C : Operator) (ω : Relations) : ServiceCoupling ω (opposite C (ω 0)) :=
  admit_coupling _ _

theorem opposite_level (a : Level u C) : Level u (opposite C) :=
  admit_level ((a.pull (Routed.input.pair sample_route)).imp .bot)

theorem opposite_fails (C : Operator) (p : Predicate) (c : Tree) :
    ¬(catalogued C p c (sampleState c) ↔ opposite C p (sampleState c)) := by
  intro e
  have f : catalogued C p c (sampleState c) ↔ ¬catalogued C p c (sampleState c) :=
    e.trans (sample_exact ..)
  have neg := fun h => f.mp h h
  exact neg (f.mpr neg)

def opposeRows (k i : Nat) : List Row :=
  [⟨12,308,i,0,0,0,0⟩,⟨13,k,0,0,0,0,0⟩,⟨12,307,k+1,0,0,0,0⟩,⟨13,k+2,1,0,0,0,0⟩,
   ⟨12,k+3,317,0,0,0,0⟩,⟨11,316,k+4,0,0,0,0⟩,⟨10,311,k+5,0,0,0,0⟩]

theorem oppose_small (le : k+7 ≤ cap) (lt : i < k) : Small (opposeRows k i) := by
  have a : k+5 < 65536 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ 2) le)
  have b := Nat.lt_of_succ_lt a
  have c := Nat.lt_of_succ_lt b
  have d := Nat.lt_of_succ_lt c
  have e := Nat.lt_of_succ_lt d
  have f := Nat.lt_of_succ_lt e
  have g := Nat.lt_trans lt f
  intro r hr
  simp only [opposeRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Row.small,a,b,c,d,e,f,g]

theorem oppose_read (init : readNodes inputBase ss = some (t,[]))
    (root : AtNode t i (fun ω ρ => C (ω 0) (reg false ρ))) :
    ∃ v, readNodes t (opposeRows t.size i) = some (v,[]) ∧
      AtNode v (t.size+6) (fun ω ρ => opposite C (ω 0) (reg false ρ)) := by
  obtain ⟨given,copy,eq,perm,bot⟩ := input_ready
  obtain ⟨x,a,h⟩ := (copy.more init).imp root
  obtain ⟨y,b,q⟩ := h.all (by decide : 0 < 64)
  have ab := append_read a b
  obtain ⟨z,c,r⟩ := (given.more (append_read init ab)).imp q
  obtain ⟨p,d,s⟩ := r.all (by decide : 1 < 64)
  have ad := append_read ab (append_read c d)
  obtain ⟨m,e,neg⟩ := s.imp (bot.more (append_read init ad))
  have ae := append_read ad e
  obtain ⟨n,f,alt⟩ := (perm.more (append_read init ae)).or neg
  have af := append_read ae f
  obtain ⟨v,g,goal⟩ := (eq.more (append_read init af)).and alt
  have read := append_read af g
  simp only [read_size f,read_size e,read_size d,read_size c,read_size b,read_size a,
    List.length_singleton] at read goal
  refine ⟨v,read,goal.congr (fun ω ρ => ?_)⟩
  apply and_congr_right
  intro _
  apply or_congr_right
  let x := (ρ.1 0).right.right.right
  let arg := Tree.fork x (sampleState x)
  change ((∀ a, a = arg → ∀ b, b = a → C (ω 0) b) → False) ↔ ¬C (ω 0) arg
  exact ⟨fun no h => no (fun _ e _ f => (f.trans e).symm ▸ h),
    fun no h => no (h arg rfl arg rfl)⟩

def catalogueMap : Maps := ⟨.shift 0 318,.same,.same⟩

theorem catalogue_move (src : readNodes #[] rs = some (t,[])) (f : formula t i)
    (clean : absent t i 62) (room : rs.length ≤ 64687)
    (meaning : ∀ ω ρ, (semantics rs ω i ρ).2 ↔ C (ω 0) (reg false ρ)) :
    ∃ ss v, Relocates catalogueMap rs ss ∧ readNodes inputBase ss = some (v,[]) ∧
      AtNode v (catalogueMap.node.atIndex i) (fun ω ρ => C (ω 0) (reg false ρ)) := by
  have start : Renames catalogueMap.node #[] inputBase := by
    constructor <;> intro i h <;> exact False.elim (Nat.not_lt_zero _ h)
  have fit : inputBase.size + rs.length ≤ 65536 := by
    rw [input_size]
    exact Nat.le_trans (Nat.add_le_add_left room _) (by decide)
  obtain ⟨ss,v,l,read,a⟩ := move_nodes (m := catalogueMap) start (Nat.zero_le _)
    (j := 318) rfl (by rw [input_size]; rfl) fit src
  refine ⟨ss,v,l,read,a.prop f,a.absent (formula_lt f) clean,?_⟩
  intro w xs q ω d m ρ
  rw [(a.extend q).read (interpret_model (empty_model ω) src).1 m (formula_lt f)]
  exact meaning _ _

def defeats (C : Operator) (n : Nat) :=
  ∃ ds j, ds.length = n+27 ∧ WitnessProof (opposite C) ds j ∧ tracks (opposite C) ds j ∧
    (statement couplingPin).length = 756 ∧
    (certificate couplingPin (serviceRows ds j)).length = 6+13*(n+848) ∧
    check (n+848) (statement couplingPin) (certificate couplingPin (serviceRows ds j)) = .closed ∧
    (∀ p c, ¬(catalogued C p c (sampleState c) ↔ opposite C p (sampleState c))) ∧
    (∀ ω, ServiceCoupling ω (opposite C (ω 0))) ∧
    (∀ u, Level u C → Level u (opposite C))

theorem finite_gap (src : readNodes #[] rs = some (t,[])) (small : Small rs) (f : formula t i)
    (clean : absent t i 62) (room : rs.length ≤ 64687)
    (meaning : ∀ ω ρ, (semantics rs ω i ρ).2 ↔ C (ω 0) (reg false ρ)) :
    defeats C rs.length := by
  obtain ⟨ss,v,l,read,root⟩ := catalogue_move src f clean room meaning
  obtain ⟨w,last,answer⟩ := oppose_read read root
  have enough : v.size+7 ≤ cap := by
    rw [read_size read,input_size,l.length,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right room 7) 318) (by decide)
  let ds := inputHeads ++ (ss ++ opposeRows v.size (catalogueMap.node.atIndex i))
  have len : ds.length = rs.length+27 := by
    rw [show ds.length = 20+(ss.length+7) from by
      unfold ds; rw [List.length_append,List.length_append]; rfl,l.length,Nat.add_comm 20,Nat.add_assoc]
  have all : Small ds := Small.both.mpr ⟨input_small,Small.both.mpr
    ⟨l.short small,oppose_small enough (formula_lt root.typed)⟩⟩
  have proof : WitnessProof (opposite C) ds (v.size+6) := service_build
    (append_read input_read (append_read read last)) (fun _ => all) answer.typed answer.free
    (fun ω d m => answer.reads (xs := []) rfl m)
  have fit : ds.length+821 ≤ cap := by
    rw [len,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right room _) (by decide)
  obtain ⟨ok,pin,size⟩ := proof.wire fit
  rw [len,Nat.add_assoc] at ok size
  exact ⟨ds,_,len,proof,proof.valid (opposite_valid C),pin,size,ok,opposite_fails C,
    opposite_valid C,fun _ => opposite_level⟩

theorem finite_pin_gap {pin : Bytes} {g : Grants} {a s : Nat}
    (p : request pin = some (goal t g a i s)) (clean : absent t i 62)
    (room : t.size ≤ 64687)
    (meaning : ∀ ω d, Model ω t d → ∀ ρ, (d i ρ).2 ↔ C (ω 0) (reg false ρ)) :
    defeats C t.size := by
  obtain ⟨ds,_,_,short,_,src,_⟩ := pin_parts p
  have size := read_size src
  rw [Array.size_empty,Nat.zero_add] at size
  rw [size] at room ⊢
  exact finite_gap src short (request_good p).1.observation clean room
    (fun ω => meaning ω _ (interpret_model (empty_model ω) src).1)

end OathKernel
