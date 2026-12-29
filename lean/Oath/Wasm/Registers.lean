import Oath.Wasm.Route

namespace Oath.Wasm.Structural
open Oath.BIR (Loc)
open Oath.BIR.Generic (Datum Values)
set_option backward.match.sparseCases false

scoped instance : LawfulBEq Nat where
  eq_of_beq := Nat.eq_of_beq_eq_true
  rfl := Nat.beq_refl _

scoped instance : ReflBEq Nat where
  rfl := Nat.beq_refl _

variable {c d : Site} {ls : Locals} {l : Layout} {fs : List Frame} {v : Values}
  {i j a : Nat} {x y : Loc}

theorem read_after (ty : c.ty i = some .i64) :
    c.get (put ls i (raw a)) i = some (raw a) := by
  delta Site.get Site.frame Frame.get
  unfold Site.ty at ty
  dsimp only
  rw [ty,put,List.lookup_cons,beq_self_eq_true]
  rfl

theorem read_other (ne : j ≠ i) : c.get (put ls i (raw a)) j = c.get ls j := by
  have lookup : (put ls i (raw a)).lookup j = ls.lookup j := by
    simp only [put,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    induction ls with
    | nil => rfl
    | cons h t ih =>
      obtain ⟨k,w⟩ := h
      by_cases eq : k = i
      · subst k; simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih
      · simp only [List.filter_cons,bne_iff_ne.mpr eq,ite_true,List.lookup_cons,ih]
  delta Site.get Site.frame Frame.get
  dsimp only
  rw [lookup]

theorem Env.update (e : Env c ls fs) (ty : c.ty i = some .i64) (n : Nat) :
    Env c (put ls i (raw n)) fs := by
  refine ⟨e.healthy,e.fn,?_,?_,e.callers⟩
  · rw [put,List.all_cons,ty]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr (fun z hz =>
      List.all_eq_true.mp e.bindings z (List.mem_filter.mp hz).1)⟩
  · apply List.all_eq_true.mpr
    intro j h
    by_cases eq : j = i
    · subst j; rw [read_after ty]; rfl
    · rw [read_other eq]; exact List.all_eq_true.mp e.params _ h

theorem Layout.separate (a : l.has x = true) (b : l.has y = true)
    (eq : l.addr x = l.addr y) : x = y := by
  cases x <;> cases y <;> simp only [has,addr,decide_eq_true_eq] at a b eq
  · exact congrArg _ (Nat.add_left_cancel eq)
  · exact False.elim (Nat.not_lt_of_le (Nat.le_add_right ..) (eq.symm ▸ b))
  · exact False.elim (Nat.not_lt_of_le (Nat.le_add_right ..) (eq ▸ a))
  · exact congrArg _ eq

theorem Layout.before_pc (ok : l.has x = true) : l.addr x < l.pc := by
  cases x with
  | reg => exact Nat.add_lt_add_left (of_decide_eq_true ok) _
  | slot => exact Nat.lt_of_lt_of_le (of_decide_eq_true ok) (Nat.le_add_right ..)

theorem Readable.move (r : Readable l v c ls) (fn : d.fn = c.fn) :
    Readable l v d ls := by
  intro x datum h
  obtain ⟨n,eq,lt,has,ty,val⟩ := r x datum h
  refine ⟨n,eq,lt,has,?_,?_⟩
  · unfold Site.ty; rw [fn]; exact ty
  · exact (Site.get_move fn ls _).trans val

theorem Readable.write {f : BIR.Frame Datum} (r : Readable l f.get c ls)
    (dst : l.has x = true) (ty : c.ty (l.addr x) = some .i64) (small : a < 2^64)
    (kill : Option Loc) :
    Readable l (f.write x (.word a) kill).get c (put ls (l.addr x) (raw a)) := by
  intro y n read
  simp only [BIR.Frame.write] at read
  split at read
  · next eq =>
    subst y; cases read; exact ⟨a,rfl,small,dst,ty,read_after ty⟩
  · next ne =>
    split at read
    · contradiction
    · obtain ⟨b,eq,lt,has,t,g⟩ := r _ _ read
      exact ⟨b,eq,lt,has,t,(read_other (fun eq => ne (Layout.separate has dst eq))).trans g⟩

theorem Readable.pc (r : Readable l v c ls) (n : Nat) :
    Readable l v c (put ls l.pc (raw n)) := by
  intro x a h
  obtain ⟨b,eq,lt,has,ty,val⟩ := r _ _ h
  exact ⟨b,eq,lt,has,ty,(read_other (Nat.ne_of_lt (Layout.before_pc has))).trans val⟩

def input (ns : List Nat) : Values
  | .slot i => (lookup ns i).map Datum.word
  | .reg _ => none

def params (ns : List Nat) := (ns.map raw).zipIdx.map Prod.swap

theorem param_read {ns : List Nat} (i : Nat) : (params ns).lookup i = (lookup ns i).map raw := by
  suffices ∀ (k : Nat), (((ns.map raw).zipIdx k).map Prod.swap).lookup (k+i) = (lookup ns i).map raw from
    by simpa only [Nat.zero_add,params] using this 0
  induction ns generalizing i with
  | nil => intro k; cases i <;> rfl
  | cons a rest ih =>
    intro k
    cases i with
    | zero => simp only [Nat.add_zero,List.map_cons,List.zipIdx_cons,Prod.swap_prod_mk,
        List.lookup_cons,beq_self_eq_true]; rfl
    | succ i =>
      have ne : k + (i+1) ≠ k := Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      simp only [List.map_cons,List.zipIdx_cons,Prod.swap_prod_mk,List.lookup_cons,
        beq_eq_false_iff_ne.mpr ne,lookup]
      rw [← Nat.add_assoc, Nat.add_right_comm k i 1]
      exact ih i (k+1)

theorem param_index {a : Value} {ns : List Nat} {i : Nat} (mem : (a,i) ∈ (ns.map raw).zipIdx) :
    i < ns.length ∧ a.ty = .i64 := by
  suffices ∀ k, (a,i) ∈ (ns.map raw).zipIdx k → i < k+ns.length ∧ a.ty = .i64 from
    by simpa only [Nat.zero_add] using this 0 mem
  clear mem
  induction ns with
  | nil => intro k h; contradiction
  | cons n rest ih =>
    intro k h
    rcases List.mem_cons.mp h with eq|tail
    · cases eq; exact ⟨Nat.lt_add_of_pos_right (Nat.succ_pos _),rfl⟩
    · have h := ih (k+1) tail
      rw [Nat.add_right_comm, Nat.add_assoc] at h
      exact h

theorem lookup_exists {ns : List Nat} {i : Nat} (h : i < ns.length) :
    ∃ n, lookup ns i = some n := by
  induction ns generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons n rest ih =>
    cases i with
    | zero => exact ⟨_,rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

def Layout.matchesFn (l : Layout) (c : Site) :=
  decide (c.fn.sig = signatureOf l.arity) && l.arity ≤ l.slots &&
  (List.range l.arity).all (fun i => decide (c.ty i = some .i64)) &&
  decide (c.ty l.pc = some .i64)

theorem installed {ns : List Nat} (matchFn : l.matchesFn c = true)
    (arity : ns.length = l.arity) (small : ∀ n ∈ ns, n < 2^64) :
    Readable l (input ns) c (params ns) ∧ c.get (params ns) l.pc = some (raw 0) ∧
      (params ns).all (fun p => c.ty p.1 == some p.2.ty) = true ∧
      (List.range c.fn.sig.params.length).all (fun i => (c.get (params ns) i).isSome) = true := by
  simp only [Layout.matchesFn,Bool.and_eq_true_iff,decide_eq_true_eq] at matchFn
  obtain ⟨⟨⟨sig,le⟩,tys⟩,pc⟩ := matchFn
  have len : c.fn.sig.params.length = ns.length := by
    rw [sig,arity,signatureOf,List.length_replicate]
  have typed (j) (h : j < ns.length) : c.ty j = some .i64 :=
    of_decide_eq_true (List.all_eq_true.mp tys _ (List.mem_range.mpr (arity ▸ h)))
  have get (j n) (h : lookup ns j = some n) : c.get (params ns) j = some (raw n) := by
    have t := typed j (lookup_bound h)
    unfold Site.ty at t
    delta Site.get Site.frame Frame.get
    dsimp only
    rw [param_read,h,t]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|j) n h
    · contradiction
    · obtain ⟨a,hit,eq⟩ := Option.map_eq_some_iff.mp h
      have bound := lookup_bound hit
      cases eq
      exact ⟨a,rfl,small _ (lookup_mem hit),decide_eq_true (Nat.lt_of_lt_of_le bound (arity.symm ▸ le)),
        typed j bound,get j _ hit⟩
  · have beyond : ns.length ≤ l.pc := arity.symm ▸ Nat.le_trans le (Nat.le_add_right ..)
    unfold Site.ty at pc
    delta Site.get Site.frame Frame.get
    have miss : lookup ns l.pc = none := by
      cases h : lookup ns l.pc with
      | none => rfl
      | some => exact False.elim (Nat.not_lt_of_le beyond (lookup_bound h))
    dsimp only
    rw [param_read,miss,pc,len]
    change (do guard (ns.length ≤ l.pc); pure (raw 0)) = some (raw 0)
    rw [guard,ite_eq_left beyond]
    rfl
  · apply List.all_eq_true.mpr
    intro p h
    obtain ⟨⟨a,j⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨bound,t⟩ := param_index mem
    simp only [Prod.swap_prod_mk,typed j bound,t]
    rfl
  · rw [len]
    exact List.all_eq_true.mpr fun j h => by
      obtain ⟨a,read⟩ := lookup_exists (List.mem_range.mp h)
      rw [get j a read]; rfl

end Oath.Wasm.Structural
