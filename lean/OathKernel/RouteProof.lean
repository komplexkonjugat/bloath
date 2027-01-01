import OathKernel.LeafReplay

/- The substitution table shifts by a constant offset. The fact table
   need not: two local facts may now refer to one and the same earlier fact. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

structure RoutedProof (u : Table) (m : Maps) (f : ImportMap)
    (prior : List Exported) (start b o : Book) : Prop where
  plugs : Memorized u m b.plugs o.plugs
  facts : Remembers u f m.node b.facts o.facts
  old : PresentsExports o prior
  offset : b.plugs.size+start.plugs.size = o.plugs.size

variable {f : ImportMap} {m : Maps} {a b k i j w z n : Nat} {r : Row}
    {t u v : Table} {h g : Grants} {p q : Fact} {o c d start : Book} {prev : List Exported}
    {ps rs ss : List Row} {pin cert : Bytes}

theorem RoutedProof.beginAt (u : Table) (m : Maps) (f : ImportMap)
    (old : PresentsExports o prev) : RoutedProof u m f prev o {} o :=
  ⟨Saved.empty _ _ _ _,by simp [Remembers],old,Nat.zero_add _⟩

theorem plug_opcode {x : Plug} (ok : plugStep t o.plugs r = some x) : r.op < 31 := by
  unfold plugStep at ok
  split at ok
  next tag => rw [tag]; decide
  split at ok <;> try contradiction
  rename_i tag
  rw [tag.1]
  decide

theorem route_one (context : Routing t u v m f g h prev) (aligned : Aligned m start)
    (prior : RoutedProof u m f prev start c o) (fit : o.size+charge f r ≤ 65536)
    (sm : r.small) (ok : submit u h c r = some d) :
    ∃ qs o', Small qs ∧ qs.length = charge f r ∧ qs.foldlM (submit v g) o = some o' ∧
      RoutedProof u m f prev start d o' := by
  unfold submit at ok
  split at ok
  next low =>
    split at ok <;> try contradiction
    rename_i entry e
    cases ok
    have len : charge f r = 1 := by
      rw [charge,ite_eq_right (Nat.ne_of_lt (plug_opcode e)),ite_eq_right (Nat.ne_of_lt low)]
    rw [len] at fit
    obtain ⟨bound,fields,step⟩ := move_plug context.nodes prior.plugs e
    let c' := {o with plugs := o.plugs.push (entry.rename m.node)}
    have good : submit v g o (fields.move m r) = some c' := by
      rw [submit,ite_eq_left (show (fields.move m r).op < 32 from low),step]
    refine ⟨[fields.move m r],c',Small.single (fields.short m sm),len.symm,?_,?_,
      prior.facts,prior.old,?_⟩
    · rw [List.foldlM_cons,good]; rfl
    · apply Saved.push prior.plugs bound
      rw [aligned.sub _ (by rw [prior.offset]; exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) fit),
          prior.offset]
    simp only [c',Array.size_push,Nat.succ_add,prior.offset]
  next high =>
    split at ok <;> try contradiction
    rename_i result e
    split at ok <;> try contradiction
    rename_i valid
    cases ok
    obtain ⟨src,dst⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨qs,o',short,len,log,same,now⟩ :=
      fact_replay context prior.old prior.plugs prior.facts fit sm high e src dst
    refine ⟨qs,o',short,len,log,?_,Remembers.push prior.facts log ⟨formula_lt src,formula_lt dst⟩ now,
      prior.old.later log,?_⟩
    · rw [same]; exact prior.plugs
    rw [same]; exact prior.offset

theorem route_block (context : Routing t u v m f g h prev) (aligned : Aligned m start)
    (prior : RoutedProof u m f prev start c o) (fit : o.size+bill f rs ≤ 65536)
    (sm : Small rs) (ok : rs.foldlM (submit u h) c = some d) :
    ∃ qs o', Small qs ∧ qs.length = bill f rs ∧ qs.foldlM (submit v g) o = some o' ∧
      RoutedProof u m f prev start d o' := by
  induction rs generalizing c o with
  | nil => cases ok; exact ⟨[],o,by simp [Small],rfl,rfl,prior⟩
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    cases first : submit u h c r with
    | none => rw [first] at ok; contradiction
    | some next =>
      rw [first] at ok
      rw [bill,← Nat.add_assoc] at fit
      obtain ⟨xs,o',sx,lx,log,seen⟩ := route_one context aligned prior
        (Nat.le_trans (Nat.le_add_right ..) fit) (sm _ List.mem_cons_self) first
      have room : o'.size+bill f rs ≤ 65536 := by rw [book_count log,lx]; exact fit
      obtain ⟨ys,o'',sy,ly,log',seen'⟩ :=
        ih seen room (fun _ q => sm _ (List.mem_cons_of_mem _ q)) ok
      refine ⟨xs++ys,o'',Small.both.mpr ⟨sx,sy⟩,?_,?_,seen'⟩
      · rw [List.length_append,lx,ly,bill]
      rw [checked_prefix,log]; exact log'

def transferred (f : ImportMap) (z : Nat) := bits 64 (hit (collectBits f z 64))

theorem transferred_exact (f : ImportMap) (z : Nat) : translates f z (transferred f z) := by
  intro j
  rw [transferred,hit_bits,← collect_translates f z j]
  simp only [hit,← Bool.and_assoc,Bool.and_self]

theorem Accepted.payload (given : Accepted pin cert (goal t h a b k) z n) (f : ImportMap) :
    ∃ ds rs u book, ∃ j : Nat, Small ds ∧ Small rs ∧ readNodes t ds = some (u, []) ∧
      rs.foldlM (submit u h) {} = some book ∧ book.facts[j]? = some ⟨a,b,z⟩ ∧
      payloadCost f pin cert = ds.length+bill f rs ∧ ds.length+rs.length = n := by
  obtain ⟨xs,ys,req,sh,sy,rfl,rfl,_,bound,good,ok⟩ := exact_check.mp given.pass
  have loadEq : request (statement xs) = some req :=
    Option.bind_eq_some_iff.mpr ⟨xs,framing.mpr ⟨sh,rfl⟩,good⟩
  rw [given.subject] at loadEq
  cases loadEq
  have openEq : openProof (statement xs) (certificate xs ys) = some ys :=
    proof_frame.mpr ⟨Nat.le_trans (Nat.le_add_right ..) bound,sy,rfl⟩
  have size := given.size
  rw [certificate_length,← (request_count good).2] at size
  have len := Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13)
    (Nat.add_left_cancel size))
  rw [payloadCost,openEq,Option.getD_some]
  unfold verify at ok
  split at ok <;> try contradiction
  rename_i u tail read
  split at ok <;> try contradiction
  rename_i answer rev sep
  split at ok <;> try contradiction
  rename_i book log
  unfold finish at ok
  split at ok <;> try contradiction
  rename_i tag
  split at ok <;> try contradiction
  rename_i p lookup
  split at ok <;> try contradiction
  rename_i endpt
  cases ok
  have e := congrArg List.reverse sep
  rw [List.reverse_reverse,List.reverse_cons] at e
  obtain ⟨ds,eq,re⟩ := split_read read
  rw [eq,e] at sy len ⊢
  have small := Small.both.mp sy
  refine ⟨ds,rev.reverse,u,book,answer.a,small.1,(Small.both.mp small.2).1,re,log,?_,?_,?_⟩
  · rw [lookup]
    exact congrArg some (show p = ⟨a,b,p.used⟩ from by
      rw [← (show p.a = a from endpt.1),← (show p.b = b from endpt.2)])
  · rw [bill_append,bill_append,bill_nodes re,bill,bill,charge,ite_eq_left tag.1,
        Nat.zero_add,Nat.add_zero]
  rw [List.length_append,List.length_append,List.length_singleton,← Nat.add_assoc] at len
  exact Nat.succ.inj len

theorem payload_bound (given : Accepted pin cert (goal t h a b k) z n) (f : ImportMap) :
    payloadCost f pin cert ≤ n+n := by
  obtain ⟨ds,rs,_,_,_,_,_,_,_,_,cost,len⟩ := given.payload f
  rw [cost,← len,Nat.add_add_add_comm]
  exact Nat.add_le_add (Nat.le_add_right ..) (bill_le ..)

end OathKernel
