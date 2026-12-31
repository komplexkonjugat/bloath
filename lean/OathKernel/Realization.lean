import OathKernel.GenericReplay
import OathKernel.Parameter

/- The fixed producer is closed by six instructions independently of
   the size, depth and meaning of the new parameter definition. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def useParameter (k : Nat) : List Row :=
  [⟨41,0,k+4,0,0,0,0⟩, ⟨34,k+3,0,0,0,0,0⟩,
   cutRow (k+3) 296 214 209, cutRow (k+3) 56 215 212,
   openRow (k+4) 56 62 216, cutRow 0 56 213 217]

def Book.put (o : Book) (x y : Nat) : Book := {o with facts := o.facts.push ⟨x,y,0⟩}

variable {v t : Table} {rs ss : List Row} {k i j : Nat} {ω : Relations} {d : Den}
    {F : Operator} {n : Nat} {o : Book} {p : Fact}

theorem Book.here (s : o.facts.size = j) (x y : Nat) :
    (o.put x y).facts[j]? = some ⟨x,y,0⟩ := s ▸ Array.getElem?_push_size

theorem Book.prior (e : o.facts[i]? = some p) (x y : Nat) :
    (o.put x y).facts[i]? = some p := by
  have lt := (Array.getElem?_eq_some_iff.mp e).1
  rw [Book.put,Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt]
  exact e

theorem use_small (h : k+5 ≤ cap) : Small (useParameter k) := by
  have a : k+4 < 65536 := Nat.lt_succ_of_le (Nat.le_of_succ_le h)
  have b := Nat.lt_of_succ_lt a
  intro r hr
  simp only [useParameter,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Row.small,a,b,cutRow,openRow]

def TracksWitness (k : Nat) (o : Book) :=
  o.facts[213]? = some ⟨0,k+4,0⟩ ∧ o.facts[215]? = some ⟨k+3,296,0⟩ ∧
  o.facts[212]? = some ⟨296,56,0⟩ ∧ o.facts[218]? = some ⟨0,56,0⟩

theorem parameter_replay (a : Parameter v k i) (gen : generated o)
    (top : hd v 0 = .top) (g : formula v 296) (b : formula v 56) (free : absent v 56 62) :
    ∃ last, (useParameter k).foldlM (submit v #[]) o = some last ∧ TracksWitness k last := by
  obtain ⟨size,left,right⟩ := gen
  have f : formula v (k+3) := by rw [formula,a.data]
  have l : formula v (k+4) := by rw [formula,a.hide]
  have h : formula v 0 := by rw [formula,top]
  let o1 := o.put 0 (k+4)
  let o2 := o1.put (k+3) 0
  let o3 := o2.put (k+3) 296
  let o4 := o3.put (k+3) 56
  let o5 := o4.put (k+4) 56
  let o6 := o5.put 0 56
  have a1 : o1.facts[213]? = some ⟨0,k+4,0⟩ := Book.here size _ _
  have a2 : o2.facts[214]? = some ⟨k+3,0,0⟩ :=
    Book.here (by simp [o1,Book.put,size]) _ _
  have a3 : o3.facts[215]? = some ⟨k+3,296,0⟩ :=
    Book.here (by simp [o2,o1,Book.put,size]) _ _
  have a4 : o4.facts[216]? = some ⟨k+3,56,0⟩ :=
    Book.here (by simp [o3,o2,o1,Book.put,size]) _ _
  have a5 : o5.facts[217]? = some ⟨k+4,56,0⟩ :=
    Book.here (by simp [o4,o3,o2,o1,Book.put,size]) _ _
  have a6 : o6.facts[218]? = some ⟨0,56,0⟩ :=
    Book.here (by simp [o5,o4,o3,o2,o1,Book.put,size]) _ _
  have use : o2.facts[209]? = some ⟨0,296,0⟩ := Book.prior (Book.prior left _ _) _ _
  have drop : o3.facts[212]? = some ⟨296,56,0⟩ :=
    Book.prior (Book.prior (Book.prior right _ _) _ _) _ _
  have given : o5.facts[213]? = some ⟨0,k+4,0⟩ :=
    Book.prior (Book.prior (Book.prior (Book.prior a1 _ _) _ _) _ _) _ _
  have p1 : submit v #[] o ⟨41,0,k+4,0,0,0,0⟩ = some o1 := by
    simp [submit,infer,nullary,a.checks,h,l,o1,Book.put]
  have p2 : submit v #[] o1 ⟨34,k+3,0,0,0,0,0⟩ = some o2 := by
    simp [submit,infer,nullary,top,h,f,o2,Book.put]
  have p3 : submit v #[] o2 (cutRow (k+3) 296 214 209) = some o3 := cut_one f g a2 use
  have p4 : submit v #[] o3 (cutRow (k+3) 56 215 212) = some o4 := cut_one f b a3 drop
  have p5 : submit v #[] o4 (openRow (k+4) 56 62 216) = some o5 := right_project a.hide free b a4
  have p6 : submit v #[] o5 (cutRow 0 56 213 217) = some o6 := cut_one h b given a5
  exact ⟨o6,by simp [useParameter,p1,p2,p3,p4,p5,p6],Book.prior given _ _,
    Book.prior (Book.prior (Book.prior a3 _ _) _ _) _ _,
    Book.prior (Book.prior (Book.prior drop _ _) _ _) _ _,a6⟩

def serviceRows (rs : List Row) (i : Nat) :=
  let k := 298 + rs.length
  (genericHeads.drop 57 ++ (rs ++ defineAt k i)) ++
    ((genericSteps ++ useParameter k) ++ [closeRow 218])

theorem service_count (rs : List Row) (i : Nat) :
    couplingPin.length + (serviceRows rs i).length = rs.length + 821 := by
  simp only [serviceRows,List.length_append,List.length_singleton]
  change 58+(241+(rs.length+5)+(510+6+1)) = _
  rw [Nat.add_comm 241,Nat.add_assoc rs.length,Nat.add_assoc rs.length,Nat.add_comm 58,
    Nat.add_assoc]

def WitnessProof (F : Operator) (rs : List Row) (i : Nat) :=
  let k := 298+rs.length
  ∃ v o,
    readNodes genericBase (rs ++ defineAt k i) = some (v,[]) ∧
    (genericSteps ++ useParameter k).foldlM (submit v #[]) {} = some o ∧
    TracksWitness k o ∧ Parameter v k i ∧ hd v 296 = .hide 295 63 ∧
    (∀ ω d, Model ω v d → ∀ ρ,
      ((d (k+3) ρ).2 ↔ ρ.2 62 = F (ω 0)) ∧
      ((d 295 ρ).2 ↔ ρ.2 63 = restrictCode (ω 0) (ρ.2 62) ∧ ServiceCoupling ω (ρ.2 63))) ∧
    verify (goal serviceBase #[] 0 56 1) (serviceRows rs i) = some 0 ∧
    (rs.length+821 ≤ cap → check (rs.length+821) (statement couplingPin)
      (certificate couplingPin (serviceRows rs i)) = .closed)

theorem generic_iff (ω : Relations) (Q R : Predicate) :
    GenericBody ω Q R ↔ R = restrictCode (ω 0) Q ∧ ServiceCoupling ω R := by
  rw [← enforce_eq]
  apply and_congr_left
  intro _
  exact ⟨fun h => funext (fun z => propext ⟨(h z).1,(h z).2⟩),
    fun e z => by rw [e]; exact ⟨id,id⟩⟩

theorem service_build (init : readNodes genericBase rs = some (t,[]))
    (short : rs.length+821 ≤ cap → Small rs) (typed : formula t i) (clear : absent t i 62)
    (body : ∀ ω d, Model ω t d → ∀ ρ, (d i ρ).2 ↔ F (ω 0) (reg false ρ)) :
    WitnessProof F rs i := by
  have slot := head_mono init (i := 57) (p := .probe 2 62) rfl
  have x := head_mono init (i := 2) (p := .var 0) rfl
  obtain ⟨v,endRead,parameter⟩ := define_read x slot typed clear
  have ext := append_read init endRead
  have read := append_read generic_private ext
  obtain ⟨o,steps,gen⟩ := generic_preserved ext
  have top := head_mono ext (i := 0) (p := .top) rfl
  have stronger := head_mono ext (i := 296) (p := .hide 295 63) rfl
  have b : formula v 56 := formula_mono read (load_total service_read).1.observation
  have free : absent v 56 62 := by
    rw [absent,fr,keep_cell ext (by rw [generic_size]; decide)]
    rfl
  obtain ⟨book,log,tr⟩ := parameter_replay parameter gen top (by rw [formula,stronger]) b free
  have all : (genericSteps ++ useParameter t.size).foldlM (submit v #[]) {} = some book := by
    rw [checked_prefix,steps]; exact log
  have size : t.size = 298+rs.length := by rw [read_size init,generic_size]
  have verified := log_verify read all tr.2.2.2 1
  unfold WitnessProof serviceRows
  simp only [← size]
  refine ⟨v,book,ext,all,tr,parameter,stronger,?_,verified,?_⟩
  · intro ω d m ρ
    obtain ⟨_,old,_⟩ := read_extends (empty_model ω) (append_read generic_read init)
    refine ⟨parameter.read m (later_read endRead m ⟨_,old⟩ typed (body ω)) ρ,?_⟩
    rw [generic_readout ext m ρ]
    exact generic_iff ..
  intro fit
  have bound : t.size+5 ≤ cap := by
    rw [size,Nat.add_comm 298,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 298+5 ≤ 821) _) fit
  have expr := Small.both.mpr ⟨generic_small.1,Small.both.mpr ⟨short fit,
    define_small bound (formula_lt typed)⟩⟩
  have ins := Small.both.mpr ⟨Small.both.mpr ⟨generic_small.2,use_small bound⟩,
    Small.single (show (closeRow 218).small by simp [closeRow,Row.small])⟩
  have pin := (framing.mp (show decode (statement couplingPin) = some couplingPin from
    by decide +kernel)).1
  have count := service_count rs i
  unfold serviceRows at count
  simp only [← size] at count
  exact closed_iff.mpr (exact_check.mpr ⟨_,_,_,pin,Small.both.mpr ⟨expr,ins⟩,rfl,rfl,
    Nat.le_of_eq count,Nat.le_trans (Nat.le_of_eq count) fit,service_read,verified⟩)

end OathKernel
