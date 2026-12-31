import OathKernel.Imports

/- A use of a previously proved contract can be redirected to an
   earlier fact, including when a client uses that contract repeatedly.
   The answer and every later instruction may use the redirection. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

def retag (i : IndexMap) (p : Fact) (z : Nat) : Fact :=
  ⟨i.atIndex p.a,i.atIndex p.b,z⟩

def Supplied (f : ImportMap) (i : IndexMap) (p : Fact) (y : Facts) :=
  ∃ j : Nat, ∃ z, y[j]? = some (retag i p z) ∧ translates f p.used z

def Remembers (t : Table) (f : ImportMap) (i : IndexMap) (x y : Facts) :=
  ∀ {k : Nat} {p}, x[k]? = some p → (p.a < t.size ∧ p.b < t.size) ∧ Supplied f i p y

variable {f : ImportMap} {m : Maps} {a b k i j w z : Nat} {r : Row}
    {t v : Table} {h g : Grants} {p q : Fact} {x y : Facts} {u u' : Plugs}
    {o o' : Book} {rs : List Row}

theorem fact_reference (h : x[i]? = some p) (fit : x.size ≤ 65536) : i < 65536 := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  exact Nat.lt_of_lt_of_le lt fit

theorem Row.change (s : r.small) (l : i < 65536) (r' : j < 65536) :
    ({r with c := i,d := j} : Row).small :=
  ⟨s.1,s.2.1,s.2.2.1,l,r',s.2.2.2.2.2⟩

theorem Remembers.push {a : IndexMap}
    (old : Remembers t f a x o.facts)
    (more : rs.foldlM (submit v g) o = some o')
    (valid : p.a < t.size ∧ p.b < t.size) (now : Supplied f a p o'.facts) :
    Remembers t f a (x.push p) o'.facts := by
  intro i q h
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.size_push] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · rw [Array.getElem?_push_lt l,← Array.getElem?_eq_getElem l] at h
    obtain ⟨a,j,z,look,b⟩ := old h
    exact ⟨a,j,z,retains_fact more look,b⟩
  rw [Array.getElem?_push_size,Option.some.injEq] at h
  rw [← h]
  exact ⟨valid,now⟩

theorem normal_replay (map : Renames m.node t v) (order : Ordered t)
    (sub : Memorized t m u u') (prev : Remembers t f m.node x y)
    (fit : y.size ≤ 65536) (sm : r.small) (ordinary : r.op ≠ 32)
    (ok : infer t h u x r = some p) (lt : p.b < t.size) (g : Grants) :
    ∃ s : Row, ∃ z, s.op = r.op ∧ s.small ∧ translates f p.used z ∧
      infer v g u' y s = some (retag m.node p z) := by
  unfold infer at ok
  rw [ite_eq_right ordinary] at ok
  split at ok
  next low =>
    split at ok <;> try contradiction
    rename_i good
    cases ok
    obtain ⟨e,pass⟩ := move_nullary map sub order good.2.2.2
    let s := (nullFields e).move m r
    refine ⟨s,0,rfl,(nullFields e).short _ sm,.zero f,?_⟩
    rw [infer,ite_eq_right (show s.op ≠ 32 from ordinary),ite_eq_left (show s.op < 48 from low)]
    exact ite_eq_left ⟨good.1,good.2.1,good.2.2.1,pass⟩
  next high =>
    split at ok <;> try contradiction
    rename_i left l
    obtain ⟨typed,i,w,first,L⟩ := prev l
    have small := fact_reference first fit
    split at ok
    next one =>
      split at ok <;> try contradiction
      rename_i good
      cases ok
      obtain ⟨a,b,pass⟩ := move_unary map sub typed good.2
      let s := {(oneFields a b).move m r with c := i}
      refine ⟨s,w,rfl,Row.change ((oneFields a b).short m sm) small sm.2.2.2.2.1,L,?_⟩
      rw [infer,ite_eq_right (show s.op ≠ 32 from ordinary),ite_eq_right (show ¬s.op < 48 from high),
        show y[s.c]? = _ from first]
      dsimp only
      rw [ite_eq_left (show s.op < 64 from one)]
      exact ite_eq_left ⟨good.1,pass⟩
    next two =>
      split at ok <;> try contradiction
      rename_i right l'
      obtain ⟨_,j,z,second,R⟩ := prev l'
      have small' := fact_reference second fit
      split at ok
      next ind =>
        split at ok <;> try contradiction
        rename_i good
        cases ok
        let s := {inductionFields.move m r with c := i,d := j}
        refine ⟨s,union w z,rfl,Row.change (inductionFields.short m sm) small small',L.both R,?_⟩
        rw [infer,ite_eq_right (show s.op ≠ 32 from ordinary),ite_eq_right (show ¬s.op < 48 from high),
          show y[s.c]? = _ from first]
        dsimp only
        rw [ite_eq_right (show ¬s.op < 64 from two),show y[s.d]? = _ from second]
        dsimp only
        rw [ite_eq_left (show s.op = 70 from ind)]
        exact ite_eq_left (move_induction map sub lt good)
      next other =>
        split at ok <;> try contradiction
        rename_i good
        cases ok
        obtain ⟨a,b,pass⟩ := move_binary map sub good
        let s := {(twoFields a b).move m r with c := i,d := j}
        refine ⟨s,union w z,rfl,Row.change ((twoFields a b).short m sm) small small',L.both R,?_⟩
        rw [infer,ite_eq_right (show s.op ≠ 32 from ordinary),ite_eq_right (show ¬s.op < 48 from high),
          show y[s.c]? = _ from first]
        dsimp only
        rw [ite_eq_right (show ¬s.op < 64 from two),show y[s.d]? = _ from second]
        dsimp only
        rw [ite_eq_right (show s.op ≠ 70 from other)]
        exact ite_eq_left pass

end OathKernel
