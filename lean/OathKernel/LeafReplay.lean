import OathKernel.Discharge

/- A grant is the only instruction that may change the number of rows.
   Direct external use costs one. A proof costs zero for a common truth
   address, or a truth introduction and a cut for two different addresses. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

structure Routing (t u v : Table) (m : Maps) (f : ImportMap) (g h : Grants)
    (prior : List Exported) : Prop where
  nodes : Renames m.node u v
  order : Ordered u
  common : ∀ i, i < t.size → m.node.atIndex i = i
  top : ∀ i, hd t i = .top → hd v i = .top
  fixed : FixedGrants m.node h
  wire : Wired t g h prior f
  small : h.size ≤ 64
  bound : g.size ≤ 64
  arena : v.size ≤ cap

def Inserted (v : Table) (g : Grants) (f : ImportMap) (node : IndexMap)
    (o : Book) (r : Row) (p : Fact) :=
  ∃ rs o', Small rs ∧ rs.length = charge f r ∧
    rs.foldlM (submit v g) o = some o' ∧ o'.plugs = o.plugs ∧ Supplied f node p o'.facts

variable {f : ImportMap} {m : Maps} {a b k i j w z n : Nat} {r : Row}
    {t u v : Table} {h g : Grants} {p q : Fact} {o c : Book} {prev : List Exported}

theorem Inserted.single {s : Row} (normal : charge f r = 1) (sm : s.small)
    (pass : submit v g o s =
      some {o with facts := o.facts.push (retag m.node p z)}) (tr : translates f p.used z) :
    Inserted v g f m.node o r p := by
  refine ⟨[s],{o with facts := o.facts.push (retag m.node p z)},Small.single sm,
    normal.symm,?_,rfl,o.facts.size,z,Array.getElem?_push_size,tr⟩
  rw [List.foldlM_cons,pass]
  rfl

def acceptPort (a b k : Nat) : Row := {op := 32,a := a,b := b,e := k}
def bridge (a b : Nat) : Row := {op := 34,a := a,b := b}

theorem via_truth (src : formula v a = true) (target : formula v b = true)
    (top : hd v k = .top) (has : o.facts[i]? = some ⟨k,b,z⟩)
    (size : v.size ≤ cap) (fit : o.size+2 ≤ 65536) (g : Grants) :
    ∃ rs o', Small rs ∧ rs.length = 2 ∧ rs.foldlM (submit v g) o = some o' ∧
      o'.plugs = o.plugs ∧ ∃ j : Nat, o'.facts[j]? = some ⟨a,b,z⟩ := by
  let mid := {o with facts := o.facts.push ⟨a,k,0⟩}
  have fk : formula v k = true := by rw [formula,top]
  have first : submit v g o (bridge a k) = some mid := by
    simp [submit,bridge,mid,infer,nullary,src,fk,top]
  have right : mid.facts[i]? = some ⟨k,b,z⟩ :=
    retains_fact (rows := [bridge a k]) (t := v) (g := g)
      (by rw [List.foldlM_cons,first]; rfl) has
  have left : mid.facts[o.facts.size]? = some ⟨a,k,0⟩ := Array.getElem?_push_size
  have last := cut_one (g := g) src target left right
  have one : o.facts.size < 65536 := Nat.lt_of_le_of_lt (Nat.le_add_left ..)
    (Nat.le_of_succ_le fit)
  have two := fact_reference has (Nat.le_of_lt one)
  have sm : Small [bridge a k,cutRow a b o.facts.size i] := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;>
      simp [bridge,cutRow,Row.small,index_word src size,index_word target size,index_word fk size,one,two]
  refine ⟨_,{mid with facts := mid.facts.push ⟨a,b,z⟩},sm,rfl,?_,rfl,
    mid.facts.size,Array.getElem?_push_size⟩
  rw [List.foldlM_cons,first]
  change [cutRow a b o.facts.size i].foldlM (submit v g) mid = _
  rw [List.foldlM_cons,last]
  rfl

theorem port_replay (context : Routing t u v m f g h prev) (old : PresentsExports o prev)
    (fit : o.size+charge f r ≤ 65536) (op : r.op = 32)
    (ok : infer u h c.plugs c.facts r = some p)
    (src : formula u p.a = true) (target : formula u p.b = true) :
    Inserted v g f m.node o r p := by
  unfold infer at ok
  rw [ite_eq_left op] at ok
  split at ok <;> try contradiction
  rename_i port found
  split at ok <;> try contradiction
  rename_i good
  cases ok
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp found
  have sub := translates.one f (Nat.lt_of_lt_of_le lt context.small)
  have ok := context.wire r.e port found
  have oldA := context.nodes.atHead good.1
  have a := context.nodes.prop src
  have b := context.nodes.prop target
  have dest : m.node.atIndex r.b = port.statement :=
    (congrArg _ good.2.1).trans (context.fixed port (Array.mem_of_getElem? found))
  cases e : f r.e with
  | external i =>
    rw [e] at ok sub
    change g[i]? = some port at ok
    obtain ⟨small,_⟩ := Array.getElem?_eq_some_iff.mp ok
    have word : i < 65536 := Nat.lt_trans (Nat.lt_of_lt_of_le small context.bound) (by decide)
    let s := acceptPort (m.node.atIndex r.a) (m.node.atIndex r.b) i
    refine Inserted.single (r := r) (m := m) (z := single i) (s := s)
      (by simp [charge,op,e]) ?_ ?_ sub
    · dsimp only [s,acceptPort,Row.small]
      exact ⟨by decide,index_word a context.arena,index_word b context.arena,
        by decide,by decide,word,by decide⟩
    change hd v (m.node.atIndex r.a) = .top at oldA
    simp only [submit,s,acceptPort,infer,ok,oldA,retag]
    rw [dest] at b ⊢
    simp [a,b]
  | proved k z =>
    rw [e] at ok sub
    change hd t k = .top ∧ ⟨port.identity,k,port.statement,z⟩ ∈ prev at ok
    obtain ⟨i,has⟩ := old _ ok.2
    change o.facts[i]? = some ⟨k,port.statement,z⟩ at has
    rw [← dest] at has
    by_cases same : k = r.a
    · have eq : m.node.atIndex r.a = k := by
        rw [← same]
        exact context.common _ (head_lt ok.1 (by intro; contradiction))
      refine ⟨[],o,by simp [Small],by simp [charge,op,e,same],rfl,rfl,i,z,?_,sub⟩
      simp only [retag,eq]
      exact has
    have len : charge f r = 2 := by simp [charge,op,e,same]
    rw [len] at fit
    obtain ⟨rs,o',sm,count,step,plugs,j,last⟩ :=
      via_truth a b (context.top _ ok.1) has context.arena fit g
    exact ⟨rs,o',sm,count.trans len.symm,step,plugs,j,z,last,sub⟩

theorem fact_replay (context : Routing t u v m f g h prev) (old : PresentsExports o prev)
    (sub : Memorized u m c.plugs o.plugs) (seen : Remembers u f m.node c.facts o.facts)
    (fit : o.size+charge f r ≤ 65536) (sm : r.small) (tag : ¬r.op < 32)
    (ok : infer u h c.plugs c.facts r = some p)
    (src : formula u p.a = true) (target : formula u p.b = true) :
    Inserted v g f m.node o r p := by
  by_cases grant : r.op = 32
  · exact port_replay context old fit grant ok src target
  have ordinary : r.op ≠ 31 := fun e => tag (by rw [e]; decide)
  have room : o.facts.size ≤ 65536 := Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_add_right ..) fit)
  obtain ⟨s,z,op,small,tr,yes⟩ := normal_replay context.nodes context.order sub seen room sm
    grant ok (formula_lt target) g
  refine Inserted.single (r := r) (m := m) (by simp [charge,grant,ordinary]) small ?_ tr
  rw [submit,ite_eq_right (show ¬s.op < 32 by rw [op]; exact tag),yes]
  exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨context.nodes.prop src,context.nodes.prop target⟩)

end OathKernel
