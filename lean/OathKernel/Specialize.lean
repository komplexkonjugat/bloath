import OathKernel.Drain

/- The same proof works with a private arithmetic library, or with the
   entire dictionary installed in front of an unbounded expression block. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {pin : Bytes} {t v : Table} {rs ss : List Row} {g : IndexMap}
  {i x y z s : Nat}

theorem drain_block (m : Renames g drainBase v) (fixed : ∀ i, i < 5 → g.atIndex i = i)
    (arg : value v x = true) (call : hd v y = .fold x 1 4 0) (out : hd v z = .eq y 1) :
    ∃ qs book, ∃ j : Nat, qs.length = 35 ∧ (v.size ≤ cap → Small qs) ∧
      qs.foldlM (submit v #[]) {} = some book ∧ book.facts[j]? = some ⟨0,z,0⟩ := by
  let addr : Maps := ⟨g,.same,.same⟩
  have align : Aligned addr {} := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨_,base,_⟩ := read_extends (empty_model (fun _ _ => False)) drain_base
  have room : Book.size {} + drainSteps.length ≤ 65536 := of_decide_eq_true rfl
  obtain ⟨steps,o,ren,log,keep⟩ := move_block (m := addr) m base.ordered
    (g := #[]) (by simp [FixedGrants]) align (Carried.empty ..) room drain_replay.1
  have size : o.plugs.size = 19 := keep.subs.symm.trans drain_replay.2.1
  have fact : o.facts[10]? = some ⟨g.atIndex 0,g.atIndex 29,0⟩ :=
    Saved.get keep.facts drain_replay.2.2
  rw [fixed 0 (by decide)] at fact
  obtain ⟨w,ok,lookup⟩ := (DrainLaw.renamed m fixed).apply arg call out size fact
  refine ⟨steps ++ instances (g.atIndex 5) (g.atIndex 6) x y z,w,o.facts.size,?_,?_,?_,lookup⟩
  · rw [List.length_append,ren.length]; rfl
  · intro fit
    have word {l : Nat} (lt : l < v.size) : l < 65536 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt lt) fit)
    exact Small.both.mpr ⟨ren.short drain_short.2,
      instances_small (g.short 5 (by decide)) (g.short 6 (by decide)) (word (value_lt arg))
        (word (head_lt call (by intro; contradiction))) (word (head_lt out (by intro; contradiction)))⟩
  rw [checked_prefix,log]
  exact ok

theorem value_mono (read : readNodes t rs = some (v,[])) (p : value t i = true) :
    value v i = true := by
  rw [value,hd,keep_cell read (value_lt p)]
  exact p

def drainStart : Table := ((readNodes #[] (drainHeads.take 5)).getD (#[],[])).1

theorem drain_private (read : readNodes drainStart rs = some (t,[]))
    (arg : value t x = true) (call : hd t y = .fold x 1 4 0) (out : hd t z = .eq y 1)
    (req : request pin = some (goal t #[] 0 z s))
    (fit : (goal t #[] 0 z s).rows + 61 ≤ cap) :
    ∃ cert, Accepted pin cert (goal t #[] 0 z s) 0 60 ∧
      cert.length = 4+pin.length+793 := by
  have start : readNodes #[] (drainHeads.take 5) = some (drainStart,[]) := rfl
  have rest : readNodes drainStart (drainHeads.drop 5) = some (drainBase,[]) := rfl
  have sm := drain_short.1
  rw [← List.take_append_drop 5 drainHeads] at sm
  obtain ⟨_,model,_⟩ := read_extends (empty_model (fun _ _ => False)) start
  let g := IndexMap.shift drainStart.size rs.length
  let m := Maps.offset g {}
  have fix : ∀ i, i < 5 → g.atIndex i = i := fun _ h => IndexMap.before h
  have ren : Renames m.node drainStart t := unchanged model (node_mono read)
    (fun _ p => keep_cell read p) fix
  have bound : t.size + (drainHeads.drop 5).length ≤ cap :=
    Nat.le_trans (Nat.add_le_add (Nat.le_succ_of_le (Nat.le_add_right ..))
      (of_decide_eq_true rfl)) fit
  obtain ⟨ds,v,move,extra,renamed⟩ := move_nodes (m := m) ren (Nat.le_refl _)
    (j := rs.length) rfl (read_size read).symm (Nat.le_succ_of_le bound) rest
  obtain ⟨qs,o,j,len,size,ok,has⟩ := drain_block renamed fix (value_mono extra arg)
    (head_mono extra call) (head_mono extra out)
  have small := size (by rw [read_size extra,move.length]; exact bound)
  have proof : Derives t #[] 0 z 0 60 :=
    ⟨ds,qs,v,o,j,move.short (Small.both.mp sm).2,small,extra,ok,has,
      by rw [move.length,len]; rfl⟩
  obtain ⟨cert,a⟩ := proof.pack req fit
  exact ⟨cert,a,a.bytes⟩

theorem drain_public (read : readNodes drainBase rs = some (t,[]))
    (arg : value t x = true) (call : hd t y = .fold x 1 4 0) (out : hd t z = .eq y 1)
    (s : Nat) :
    ∃ qs, qs.length = 36 ∧ verify (goal t #[] 0 z s) qs = some 0 ∧
      (t.size ≤ cap → Small qs) := by
  obtain ⟨_,model,_⟩ := read_extends (empty_model (fun _ _ => False)) drain_base
  have ren : Renames .same drainBase t := unchanged model (node_mono read)
    (fun _ p => keep_cell read p) (fun _ _ => rfl)
  obtain ⟨qs,o,j,len,small,log,has⟩ := drain_block ren (fun _ _ => rfl) arg call out
  have word := fact_word log has (by rw [len]; decide)
  refine ⟨qs ++ [closeRow j],by rw [List.length_append,len]; rfl,
    log_verify (ds := []) rfl log has s,fun le => Small.both.mpr ⟨small le,Small.single ?_⟩⟩
  simp [Row.small,closeRow,word]

end OathKernel
