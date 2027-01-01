import OathKernel.RelocateRules

/- Equal-length relocation of an entire proof. No traversal of a substituted
   formula, expansion of a definition, or change of rule is required. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

inductive Relocates (m : Maps) : List Row → List Row → Prop where
  | nil : Relocates m [] []
  | cons {r : Row} {rs ss} (p : Fields) :
      Relocates m rs ss → Relocates m (r::rs) (p.move m r::ss)

variable {m : Maps} {t v w : Table} {rs ss qs : List Row} {r : Row}
  {b c a d o : Book} {g : Grants} {i j : Nat}

theorem Relocates.length (h : Relocates m rs ss) : ss.length = rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Relocates.short (h : Relocates m rs ss) (p : Small rs) : Small ss := by
  induction h with
  | nil => exact p
  | cons f _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | l
    · exact f.short m (p _ List.mem_cons_self)
    exact ih (fun q hq => p q (List.mem_cons_of_mem _ hq)) _ l

theorem Relocates.ops (h : Relocates m rs ss) (p : actions rs) : actions ss := by
  induction h with
  | nil => exact p
  | cons f _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | l
    · have h := p _ List.mem_cons_self
      exact h
    exact ih (fun q hq => p q (List.mem_cons_of_mem _ hq)) _ l

theorem Relocates.identical (h : Relocates .same rs ss) : ss = rs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [ih, Fields.same]

def Maps.offset (node : IndexMap) (o : Book) : Maps :=
  ⟨node,.shift 0 o.plugs.size,.shift 0 o.facts.size⟩

structure Aligned (m : Maps) (o : Book) : Prop where
  sub : ∀ i, i+o.plugs.size < 65536 → m.sub.atIndex i = i+o.plugs.size
  fact : ∀ i, i+o.facts.size < 65536 → m.fact.atIndex i = i+o.facts.size

theorem offset_aligned (node : IndexMap) (o : Book) : Aligned (.offset node o) o :=
  ⟨fun i => IndexMap.after (Nat.zero_le i),fun i => IndexMap.after (Nat.zero_le i)⟩

theorem same_aligned : Aligned .same {} := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

structure Carried (t : Table) (m : Maps) (o b c : Book) : Prop where
  plugs : Memorized t m b.plugs c.plugs
  facts : Derived t m b.facts c.facts
  subs : b.plugs.size+o.plugs.size = c.plugs.size
  rows : b.facts.size+o.facts.size = c.facts.size

theorem Carried.empty (t : Table) (m : Maps) (c : Book) : Carried t m c {} c :=
  ⟨Saved.empty _ _ _ _,Saved.empty _ _ _ _,Nat.zero_add _,Nat.zero_add _⟩

theorem move_submit (n : Renames m.node t v) (order : Ordered t) (keep : FixedGrants m.node g)
    (off : Aligned m o) (s : Carried t m o b c) (fit : c.size < 65536)
    (h : submit t g b r = some a) :
    ∃ f : Fields, ∃ d, submit v g c (f.move m r) = some d ∧ Carried t m o a d := by
  unfold submit at h
  split at h
  next lt =>
    split at h <;> try contradiction
    rename_i p hp
    cases h
    obtain ⟨bound,f,e⟩ := move_plug n s.plugs hp
    refine ⟨f,{c with plugs := c.plugs.push (p.rename m.node)},?_,?_,s.facts,?_,s.rows⟩
    · rw [submit,ite_eq_left (show (f.move m r).op < 32 from lt),e]
    · apply Saved.push s.plugs bound
      rw [off.sub _ (by rw [s.subs]; exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) fit),s.subs]
    simp only [Array.size_push,Nat.succ_add,s.subs]
  next high =>
    split at h <;> try contradiction
    rename_i p hp
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,e⟩ := move_infer n order keep s.plugs s.facts hp (formula_lt hb)
    refine ⟨f,{c with facts := c.facts.push (p.rename m.node)},?_,s.plugs,?_,s.subs,?_⟩
    · rw [submit,ite_eq_right (show ¬(f.move m r).op < 32 from high),e]
      exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨n.prop ha,n.prop hb⟩)
    · apply Saved.push s.facts ⟨formula_lt ha,formula_lt hb⟩
      rw [off.fact _ (by rw [s.rows]; exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) fit),s.rows]
    simp only [Array.size_push,Nat.succ_add,s.rows]

theorem move_block (n : Renames m.node t v) (order : Ordered t) (keep : FixedGrants m.node g)
    (off : Aligned m o) (s : Carried t m o b c) (fit : c.size+rs.length ≤ 65536)
    (h : rs.foldlM (submit t g) b = some a) :
    ∃ ss d, Relocates m rs ss ∧ ss.foldlM (submit v g) c = some d ∧ Carried t m o a d := by
  induction rs generalizing b c with
  | nil => cases h; exact ⟨[],c,.nil,rfl,s⟩
  | cons r rs ih =>
    rw [List.foldlM_cons] at h
    cases e : submit t g b r with
    | none => rw [e] at h; contradiction
    | some next =>
      rw [e] at h
      rw [List.length_cons,← Nat.add_assoc] at fit
      obtain ⟨f,other,p,q⟩ := move_submit n order keep off s
        (Nat.lt_of_le_of_lt (Nat.le_add_right ..) fit) e
      have room : other.size+rs.length ≤ 65536 := by
        rw [submit_count p,Nat.add_right_comm]; exact fit
      obtain ⟨ss,d,l,a',m'⟩ := ih q room h
      refine ⟨_,d,.cons f l,?_,m'⟩
      rw [List.foldlM_cons,p]
      exact a'

theorem extend_block {ω : Relations} {den : Den} (model : Model ω t den)
    (bound : t.size ≤ v.size) (same : ∀ i, i < t.size → peek v i = peek t i)
    (fit : rs.length ≤ 65536) (h : rs.foldlM (submit t g) {} = some b) :
    ∃ c, rs.foldlM (submit v g) {} = some c ∧
      ∀ {i : Nat} {p}, b.facts[i]? = some p → c.facts[i]? = some p := by
  have ren : Renames .same t v := unchanged model bound same (fun _ _ => rfl)
  have size : Book.size {} + rs.length ≤ 65536 := by
    rw [show Book.size {} = 0 from rfl,Nat.zero_add]; exact fit
  obtain ⟨ss,c,l,log,car⟩ := move_block ren model.ordered (fun _ _ => rfl)
    same_aligned (Carried.empty ..) size h
  rw [l.identical] at log
  exact ⟨c,log,fun e => Saved.get car.facts e⟩

theorem read_size (read : readNodes t rs = some (v, [])) : v.size = t.size + rs.length := by
  induction rs generalizing t with
  | nil => cases read; rfl
  | cons r rs ih =>
    rw [readNodes] at read
    split at read
    · dsimp only at read
      split at read
      · rw [ih read,add,Array.size_push,Nat.succ_add]
        rfl
      contradiction
    cases read

theorem append_read (first : readNodes t rs = some (v, []))
    (second : readNodes v ss = some (w, qs)) :
    readNodes t (rs ++ ss) = some (w, qs) := by
  induction rs generalizing t with
  | nil => cases first; exact second
  | cons r rs ih =>
    rw [readNodes] at first
    rw [List.cons_append,readNodes]
    split at first
    next tag =>
      rw [ite_eq_left tag]
      dsimp only at first ⊢
      split at first
      next ok =>
        rw [ite_eq_left ok]
        exact ih first
      contradiction
    cases first

theorem split_read (read : readNodes t rs = some (v, ss)) :
    ∃ ds, rs = ds ++ ss ∧ readNodes t ds = some (v, []) := by
  induction rs generalizing t with
  | nil => cases read; exact ⟨[],rfl,rfl⟩
  | cons r rs ih =>
    rw [readNodes] at read
    split at read
    next tag =>
      dsimp only at read
      split at read
      next ok =>
        obtain ⟨ds,e,f⟩ := ih read
        refine ⟨r::ds,by rw [e,List.cons_append],?_⟩
        rw [readNodes,ite_eq_left tag,ite_eq_left ok]
        exact f
      contradiction
    cases read
    exact ⟨[],rfl,rfl⟩

theorem move_nodes (n : Renames m.node t v) (start : i ≤ t.size)
    (addr : m.node = .shift i j) (size : t.size+j = v.size)
    (fit : v.size + rs.length ≤ 65536) (read : readNodes t rs = some (w, [])) :
    ∃ ss u, Relocates m rs ss ∧ readNodes v ss = some (u, []) ∧ Renames m.node w u := by
  induction rs generalizing t v with
  | nil => cases read; exact ⟨[],v,.nil,rfl,n⟩
  | cons r rs ih =>
    rw [readNodes] at read
    split at read
    next tag =>
      dsimp only at read
      split at read
      next ok =>
        rw [List.length_cons,← Nat.add_assoc] at fit
        have next : m.node.atIndex t.size = v.size := by
          rw [addr,IndexMap.after start (by rw [size]; exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) fit),
            size]
        obtain ⟨ss,u,s,p,q⟩ := ih (n.push ok next)
          (by rw [add,Array.size_push]; exact Nat.le_succ_of_le start)
          (by rw [add,add,Array.size_push,Array.size_push,Nat.succ_add,size])
          (by rw [add,Array.size_push,Nat.add_right_comm]; exact fit) read
        have good : r.expr ≠ .bad := by intro e; rw [e] at ok; contradiction
        let R := r.expr.fields.move m r
        refine ⟨_,u,.cons r.expr.fields s,?_,q⟩
        rw [readNodes,ite_eq_left (show R.op < 16 ∨ R.op = 18 ∨ R.op = 19 from tag),
          move_expr m r good,ite_eq_left (n.sort ok)]
        exact p
      contradiction
    cases read

end OathKernel
