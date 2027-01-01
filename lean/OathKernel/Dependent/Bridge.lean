import OathKernel.Dependent.Graph
import Oath.BIR.CheckedRoots

/- Connect OathKernel.Dependent.replay (verified solely by OathKernel's
   proof-graph checker) to the surface .proof typing and model semantics.
   No legacy kernel checker is invoked. -/
namespace OathKernel.Dependent

open Oath
open Oath.BIR.Wire (itemAt)

set_option backward.match.sparseCases false
set_option maxHeartbeats 1200000

theorem nth_eq_itemAt {α : Type} (xs : List α) (i : Nat) :
    nth xs i = itemAt xs i := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem equations_eq (E : Oath.Env) : equations E = Oath.defs E := by
  funext i
  simp only [equations,Oath.defs,nth_eq_itemAt]

private theorem lookup_of_nth {Γ : Ctx} {i : Nat} {A : Term}
    (e : nth Γ i = some A) : Oath.Lookup Γ i (Term.shift (i+1) A) := by
  rw [nth_eq_itemAt] at e
  exact Oath.Lookup.get e

theorem Ty.toSurface {E : Oath.Env} {Γ : Ctx} {t A : Term}
    (h : Ty E Γ t A) : Oath.Ty E Γ t A := by
  induction h with
  | var e => exact .var (lookup_of_nth e)
  | con => exact .con
  | glob e cl => exact .glob (by rwa [← nth_eq_itemAt]) cl
  | univ => exact .univ
  | pi _ _ a b => exact .pi a b
  | lam _ _ a b => exact .lam a b
  | app _ _ f x => exact .app f x
  | conv _ eq t => exact .conv t (by rwa [← equations_eq])

theorem Checks.toSurface {E : Oath.Env} {t A : Term}
    (h : Checks E t A) : Oath.Checks E t A :=
  ⟨h.1.imp fun _ a => a.toSurface,h.2.toSurface⟩

theorem PrefixOK.toValid {E : Oath.Env} (h : PrefixOK E) : Oath.Valid E := by
  induction h with
  | start => exact .start
  | extend _ c ih => exact .extend ih c.toSurface

-- Constructive helpers (zero Classical.choice, zero omega, zero List.getElem?).
private theorem itemAt_zipIdx {α : Type} (xs : List α) (k i : Nat) :
    itemAt (xs.zipIdx k) i = (itemAt xs i).map (fun x => (x, k + i)) := by
  induction xs generalizing k i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [itemAt]
    | succ i =>
      rw [List.zipIdx_cons, itemAt, ih, Nat.add_assoc, Nat.add_comm 1 i]
      rfl

private theorem itemAt_range' (a n k : Nat) (h : k < n) :
    itemAt (List.range' a n) k = some (a + k) := by
  induction n generalizing a k with
  | zero => cases h
  | succ n ih =>
    cases k with
    | zero => simp [List.range', itemAt]
    | succ k =>
      rw [List.range', itemAt, ih (a + 1) k (Nat.lt_of_succ_lt_succ h),
        Nat.add_assoc, Nat.add_comm 1 k]

private theorem itemAt_range'_miss (a n k : Nat) (h : n ≤ k) :
    itemAt (List.range' a n) k = none := by
  exact Oath.Index.miss (by rw [List.length_range']; exact h)

private theorem itemAt_array_push_lt {α : Type} (a : Array α) (x : α) {i : Nat}
    (h : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [← Oath.Index.array, ← Oath.Index.array, Array.toList_push,
    Oath.Index.left (by rw [Array.length_toList]; exact h)]

private theorem itemAt_array_push_eq {α : Type} (a : Array α) (x : α) :
    (a.push x)[a.size]? = some x := by
  rw [← Oath.Index.array, Array.toList_push, ← Array.length_toList]
  exact Oath.Index.last _ _

private theorem mem_filter_iff {α : Type} (p : α → Bool) (xs : List α) (x : α) :
    x ∈ xs.filter p ↔ x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp [List.filter]
  | cons a as ih =>
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨.inr h1, h2⟩, fun ⟨h1, h2⟩ => by
        rcases h1 with rfl | h1
        · rw [hp] at h2; cases h2
        · exact ⟨h1, h2⟩⟩
    · simp only [↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h => by
        rcases h with rfl | ⟨h1, h2⟩
        · exact ⟨.inl rfl, hp⟩
        · exact ⟨.inr h1, h2⟩,
       fun ⟨h1, h2⟩ => by
        rcases h1 with rfl | h1
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩⟩

private theorem filter_len_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    rw [List.filter_cons]
    cases p a
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

private theorem filter_len_lt {α : Type} (p : α → Bool) (xs : List α) {x : α}
    (hm : x ∈ xs) (hf : p x = false) : (xs.filter p).length < xs.length := by
  induction xs with
  | nil => cases hm
  | cons a as ih =>
    rw [List.filter_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hf]; exact Nat.lt_succ_of_le (filter_len_le p as)
    · cases p a
      · exact Nat.lt_trans (ih hm') (Nat.lt_succ_self _)
      · exact Nat.succ_lt_succ (ih hm')

private theorem filter_eq_self_of {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.filter_cons, h a List.mem_cons_self]
    exact congrArg (a :: ·) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem filter_append_list {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).filter p = xs.filter p ++ ys.filter p := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, List.filter_cons, List.filter_cons]
    cases p a
    · exact ih
    · exact congrArg (a :: ·) ih

private theorem nat_beq_iff (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun e => e ▸ Nat.beq_refl a⟩

private theorem list_beq_iff {α : Type} [BEq α] (h : ∀ a b : α, (a == b) = true ↔ a = b) :
    ∀ (xs ys : List α), (xs == ys) = true ↔ xs = ys
  | [], [] => iff_of_true rfl rfl
  | [], _ :: _ => iff_of_false (fun e => by cases e) (fun e => by cases e)
  | _ :: _, [] => iff_of_false (fun e => by cases e) (fun e => by cases e)
  | x :: xs, y :: ys => by
    change (x == y && xs == ys) = true ↔ x :: xs = y :: ys
    rw [Bool.and_eq_true, h, list_beq_iff h]
    exact ⟨fun ⟨e1, e2⟩ => by rw [e1, e2], fun e => by cases e; exact ⟨rfl, rfl⟩⟩

private theorem dec_beq_iff {α : Type} [DecidableEq α] (a b : α) :
    (@BEq.beq α instBEqOfDecidableEq a b) = true ↔ a = b :=
  decide_eq_true_iff

private theorem decl_beq_iff (a b : Oath.Declaration) : (a == b) = true ↔ a = b :=
  dec_beq_iff a b

private theorem drop_append_le {α : Type} :
    ∀ (xs ys : List α) {k : Nat}, k ≤ xs.length → (xs ++ ys).drop k = xs.drop k ++ ys
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => by cases h
  | _ :: xs, ys, k + 1, h =>
    drop_append_le xs ys (Nat.le_of_succ_le_succ h)

private theorem mem_eraseDups_aux {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b) :
    ∀ (n : Nat) (xs : List α) (_ : xs.length ≤ n) {x : α}, x ∈ xs.eraseDups ↔ x ∈ xs
  | 0, [], _, _ => by simp
  | 0, _ :: _, h, _ => by cases h
  | n + 1, [], _, _ => by simp
  | n + 1, a :: as, h, x => by
    rw [List.eraseDups_cons, List.mem_cons, List.mem_cons]
    have hlen : (as.filter (fun b => !(b == a))).length ≤ n :=
      Nat.le_trans (filter_len_le _ as) (Nat.le_of_succ_le_succ h)
    rw [mem_eraseDups_aux hbeq n (as.filter (fun b => !(b == a))) hlen, mem_filter_iff]
    constructor
    · intro hx; rcases hx with rfl | ⟨hm, _⟩
      · exact .inl rfl
      · exact .inr hm
    · intro hx; rcases hx with rfl | hm
      · exact .inl rfl
      · cases heq : (x == a)
        · exact .inr ⟨hm, by simp⟩
        · exact .inl ((hbeq x a).mp heq)

private theorem mem_eraseDups_iff {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b)
    (xs : List α) {x : α} : x ∈ xs.eraseDups ↔ x ∈ xs :=
  mem_eraseDups_aux hbeq xs.length xs (Nat.le_refl _)

private theorem nodup_eraseDups_aux {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b) :
    ∀ (n : Nat) (xs : List α) (_ : xs.length ≤ n), xs.eraseDups.Nodup
  | 0, [], _ => List.nodup_nil
  | 0, _ :: _, h => by cases h
  | n + 1, [], _ => List.nodup_nil
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have hlen : (as.filter (fun b => !(b == a))).length ≤ n :=
      Nat.le_trans (filter_len_le _ as) (Nat.le_of_succ_le_succ h)
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups_aux hbeq n _ hlen⟩
    intro hm
    have hf := (mem_filter_iff _ _ _).mp ((mem_eraseDups_iff hbeq _).mp hm)
    have hself := (hbeq a a).mpr rfl
    rw [hself] at hf; cases hf.2

private theorem nodup_eraseDups {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b)
    (xs : List α) : xs.eraseDups.Nodup :=
  nodup_eraseDups_aux hbeq xs.length xs (Nat.le_refl _)

private theorem eraseDups_of_nodup {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b)
    {xs : List α} (h : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨notMem, tail⟩ := List.nodup_cons.mp h
    rw [List.eraseDups_cons]
    have hfilt : as.filter (fun b => !(b == a)) = as :=
      filter_eq_self_of _ as fun b hb => by
        cases heq : (b == a)
        · rfl
        · exact False.elim (notMem ((hbeq b a).mp heq ▸ hb))
    rw [hfilt, ih tail]

private theorem eraseDups_snoc_mem_aux {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b) :
    ∀ (n : Nat) (xs : List α) (_ : xs.length ≤ n) {y : α}, y ∈ xs →
      (xs ++ [y]).eraseDups = xs.eraseDups
  | 0, [], _, _, h => by cases h
  | 0, _ :: _, hle, _, _ => by cases hle
  | n + 1, [], _, _, h => by cases h
  | n + 1, a :: as, hle, y, h => by
    rw [List.cons_append, List.eraseDups_cons, List.eraseDups_cons, filter_append_list]
    congr 1
    cases heq : (y == a)
    · have ha : y ≠ a := fun eq => by rw [(hbeq y a).mpr eq] at heq; cases heq
      have hy : y ∈ as := (List.mem_cons.mp h).resolve_left ha
      have hkeep : ([y] : List α).filter (fun b => !(b == a)) = [y] := by
        simp [List.filter, heq]
      rw [hkeep]
      have hy' : y ∈ as.filter (fun b => !(b == a)) :=
        (mem_filter_iff _ _ _).mpr ⟨hy, by rw [heq]; rfl⟩
      have hlen : (as.filter (fun b => !(b == a))).length ≤ n :=
        Nat.le_trans (filter_len_le _ as) (Nat.le_of_succ_le_succ hle)
      exact eraseDups_snoc_mem_aux hbeq n _ hlen hy'
    · have hdrop : ([y] : List α).filter (fun b => !(b == a)) = [] := by
        simp [List.filter, heq]
      rw [hdrop, List.append_nil]

private theorem eraseDups_snoc_fresh_aux {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b) :
    ∀ (n : Nat) (xs : List α) (_ : xs.length ≤ n) {y : α}, y ∉ xs →
      (xs ++ [y]).eraseDups = xs.eraseDups ++ [y]
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, hle, _, _ => by cases hle
  | n + 1, [], _, _, _ => rfl
  | n + 1, a :: as, hle, y, h => by
    have ha : (y == a) = false := by
      cases heq : (y == a)
      · rfl
      · exact False.elim (h ((hbeq y a).mp heq ▸ List.mem_cons_self))
    have hy : y ∉ as := fun m => h (List.mem_cons_of_mem a m)
    rw [List.cons_append, List.eraseDups_cons, List.eraseDups_cons, List.cons_append,
      filter_append_list]
    congr 1
    have hkeep : ([y] : List α).filter (fun b => !(b == a)) = [y] := by
      simp [List.filter, ha]
    rw [hkeep]
    have hy' : y ∉ as.filter (fun b => !(b == a)) :=
      fun m => hy ((mem_filter_iff _ _ _).mp m).1
    have hlen : (as.filter (fun b => !(b == a))).length ≤ n :=
      Nat.le_trans (filter_len_le _ as) (Nat.le_of_succ_le_succ hle)
    exact eraseDups_snoc_fresh_aux hbeq n _ hlen hy'

private theorem eraseDups_length_le_aux {α : Type} [BEq α] :
    ∀ (n : Nat) (xs : List α) (_ : xs.length ≤ n), xs.eraseDups.length ≤ xs.length
  | 0, [], _ => Nat.le_refl 0
  | 0, _ :: _, h => by cases h
  | n + 1, [], _ => Nat.le_refl 0
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have hfilt := filter_len_le (fun b => !(b == a)) as
    have h1 := eraseDups_length_le_aux n _ (Nat.le_trans hfilt (Nat.le_of_succ_le_succ h))
    exact Nat.succ_le_succ (Nat.le_trans h1 hfilt)

private theorem nodup_of_eraseDups_length {α : Type} [BEq α] (hbeq : ∀ a b : α, (a == b) = true ↔ a = b)
    {xs : List α} (h : xs.eraseDups.length = xs.length) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons] at h
    have heq := Nat.succ.inj h
    have hfilt_le := filter_len_le (fun b => !(b == a)) as
    have hed_le := eraseDups_length_le_aux _ (as.filter (fun b => !(b == a))) (Nat.le_refl _)
    have hfilt_eq : (as.filter (fun b => !(b == a))).length = as.length :=
      Nat.le_antisymm hfilt_le (heq ▸ hed_le)
    have hno : a ∉ as := fun m =>
      Nat.ne_of_lt (filter_len_lt _ as m (by rw [(hbeq a a).mpr rfl]; rfl)) hfilt_eq
    have hself : as.filter (fun b => !(b == a)) = as :=
      filter_eq_self_of _ as fun b hb => by
        cases hq : (b == a)
        · rfl
        · exact False.elim (hno ((hbeq b a).mp hq ▸ hb))
    rw [hself] at heq
    exact List.nodup_cons.mpr ⟨hno, ih heq⟩

private theorem nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun m => h.1 (List.mem_map_of_mem m), ih h.2⟩

private theorem split_snoc {α : Type} : ∀ (xs : List α), xs = [] ∨ ∃ ys y, xs = ys ++ [y]
  | [] => .inl rfl
  | a :: as =>
    match split_snoc as with
    | .inl h => .inr ⟨[], a, by rw [h]; rfl⟩
    | .inr ⟨ys, y, h⟩ => .inr ⟨a :: ys, y, by rw [h]; rfl⟩

private theorem snoc_ind {α : Type} {motive : List α → Prop}
    (nil : motive []) (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) :
    ∀ xs, motive xs := by
  have go : ∀ (n : Nat) (xs : List α), xs.length = n → motive xs := by
    intro n
    induction n with
    | zero =>
      intro xs h
      cases xs with
      | nil => exact nil
      | cons _ _ => cases h
    | succ n ih =>
      intro xs h
      match split_snoc xs with
      | .inl e => subst e; cases h
      | .inr ⟨ys, y, e⟩ =>
        rw [e]
        apply snoc
        apply ih
        rw [e, List.length_append, List.length_singleton] at h
        exact Nat.succ.inj h
  exact fun xs => go xs.length xs rfl

private theorem eraseDups_append_fold (acc ys : List Nat) (h : acc.Nodup) :
    (acc ++ ys).eraseDups = ys.foldl GraphCheck.includeFirst acc := by
  refine snoc_ind (motive := fun ys => (acc ++ ys).eraseDups = ys.foldl GraphCheck.includeFirst acc)
    (by simpa using eraseDups_of_nodup nat_beq_iff h) (fun ys y ih => ?_) ys
  rw [← List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
  unfold GraphCheck.includeFirst
  cases hq : GraphCheck.has (acc ++ ys).eraseDups y
  · have hm : y ∉ acc ++ ys := fun m => by
      have := GraphCheck.has_iff.mpr ((mem_eraseDups_iff nat_beq_iff _).mpr m)
      rw [hq] at this; cases this
    rw [ite_eq_right (by decide)]
    exact eraseDups_snoc_fresh_aux nat_beq_iff _ _ (Nat.le_refl _) hm
  · have hm : y ∈ acc ++ ys := (mem_eraseDups_iff nat_beq_iff _).mp (GraphCheck.has_iff.mp hq)
    rw [ite_eq_left rfl]
    exact eraseDups_snoc_mem_aux nat_beq_iff _ _ (Nat.le_refl _) hm

private theorem label_to_validLabel {s : String} (h : label s = true) :
    Oath.validLabel s = true := by
  unfold label at h
  unfold Oath.validLabel
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hsz, hhead⟩, hall⟩ := h
  have hbyte : s.utf8ByteSize ≤ 64 := hsz
  simp only [hbyte, decide_true, Bool.true_and]
  have hascii : ('_'.toNat = 95 ∧ 'a'.toNat = 97 ∧ 'z'.toNat = 122 ∧
      'A'.toNat = 65 ∧ 'Z'.toNat = 90 ∧ '0'.toNat = 48 ∧ '9'.toNat = 57) := by decide
  cases hl : s.toUTF8.data.toList with
  | nil =>
    have : s.toUTF8.data[0]? = none := by rw [← Oath.Index.array, hl]; rfl
    rw [this] at hhead; contradiction
  | cons c cs =>
    have h0 : s.toUTF8.data[0]? = some c := by rw [← Oath.Index.array, hl]; rfl
    rw [h0] at hhead
    simp only [Option.any_some, Bool.or_eq_true, Bool.and_eq_true, nat_beq_iff,
      decide_eq_true_eq] at hhead
    have hcs := List.all_eq_true.mp (by rw [hl] at hall; exact hall)
    have hinit : ∀ x : UInt8,
        ((x.toNat = 95 ∨ 65 ≤ x.toNat ∧ x.toNat ≤ 90) ∨ 97 ≤ x.toNat ∧ x.toNat ≤ 122) →
        (x.toNat == '_'.toNat || ('a'.toNat ≤ x.toNat && x.toNat ≤ 'z'.toNat) ||
          ('A'.toNat ≤ x.toNat && x.toNat ≤ 'Z'.toNat)) = true := by
      intro x hx
      rcases hascii with ⟨h1, h2, h3, h4, h5, _, _⟩
      simp only [h1, h2, h3, h4, h5, Bool.or_eq_true, Bool.and_eq_true, nat_beq_iff,
        decide_eq_true_eq]
      rcases hx with (a | b) | d
      · exact .inl (.inl a)
      · exact .inr b
      · exact .inl (.inr d)
    simp only [Bool.and_eq_true]
    refine ⟨hinit c hhead, List.all_eq_true.mpr fun x hx => ?_⟩
    have hx' := hcs x (List.mem_cons_of_mem c hx)
    simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_iff, decide_eq_true_eq] at hx'
    rcases hx' with xi | xd
    · exact Bool.or_eq_true_iff.mpr (.inl (hinit x xi))
    · rcases hascii with ⟨_, _, _, _, _, h6, h7⟩
      exact Bool.or_eq_true_iff.mpr (.inr (by
        simp only [h6, h7, Bool.and_eq_true, decide_eq_true_eq]
        exact xd))

private theorem live_eq : ∀ n ds ps,
    Oath.Graph.live n ds ps = Dependent.live n ds ps
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | n, d :: ds, ps => by
    unfold Oath.Graph.live Dependent.live
    cases d.definition with
    | some t =>
      dsimp only
      cases hb : decide (n + d.statement.length + t.length ≤ 65536)
      · have hn : ¬(n + d.statement.length + t.length ≤ 65536) := of_decide_eq_false hb
        rw [ite_eq_right hn, ite_eq_right hn]
      · have ht : n + d.statement.length + t.length ≤ 65536 := of_decide_eq_true hb
        rw [ite_eq_left ht, ite_eq_left ht, live_eq]
    | none =>
      cases ps with
      | nil => rfl
      | cons t ts =>
        dsimp only
        cases hb : decide (n + d.statement.length + t.length ≤ 65536)
        · have hn : ¬(n + d.statement.length + t.length ≤ 65536) := of_decide_eq_false hb
          rw [ite_eq_right hn, ite_eq_right hn]
        · have ht : n + d.statement.length + t.length ≤ 65536 := of_decide_eq_true hb
          rw [ite_eq_left ht, ite_eq_left ht, live_eq]

private theorem Derives.append_surface {E F G : Oath.Env} {m₁ m₂ : Module} {p₁ p₂ : List Terms}
    (h₁ : Oath.Derives E m₁ p₁ F) (h₂ : Oath.Derives F m₂ p₂ G) :
    Oath.Derives E (m₁ ++ m₂) (p₁ ++ p₂) G := by
  induction h₁ with
  | done => exact h₂
  | defn k a b c _ ih => exact .defn k a b c (ih h₂)
  | thm k a b c _ ih => exact .thm k a b c (ih h₂)

private theorem localTable_eq_reloc {slots : Slots} {slotFn : Nat → Nat} {stop : Nat}
    (agree : ∀ i, slotFn i < stop ↔ (slots[i]?.getD stop) < stop)
    (same : ∀ i, slotFn i < stop → slots[i]?.getD stop = slotFn i)
    (t : Terms) :
    localTable slots stop t = Oath.table stop (t.map (Oath.Node.reloc slotFn)) := by
  unfold localTable
  have step (acc : Array Term) (n : Node) :
      Oath.expand stop acc (relocate slots stop n) =
      Oath.expand stop acc (Oath.Node.reloc slotFn n) := by
    cases n with
    | glob i =>
      simp only [relocate, Oath.Node.reloc, Oath.expand]
      cases hq : decide (slotFn i < stop)
      · have hn : ¬(slotFn i < stop) := of_decide_eq_false hq
        rw [ite_eq_right (fun hs => hn ((agree i).mpr hs)), ite_eq_right hn]
      · have ht : slotFn i < stop := of_decide_eq_true hq
        rw [ite_eq_left ((agree i).mp ht), ite_eq_left ht, same i ht]
    | _ => rfl
  have fold (xs : Terms) (acc : Array Term) :
      (xs.map (relocate slots stop)).foldlM (fun a n => a.push <$> Oath.expand stop a n) acc =
      (xs.map (Oath.Node.reloc slotFn)).foldlM (fun a n => a.push <$> Oath.expand stop a n) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons n ns ih =>
      simp only [List.map_cons, List.foldlM_cons, step]
      cases Oath.expand stop acc (Oath.Node.reloc slotFn n) with
      | none => rfl
      | some v => exact ih (acc.push v)
  unfold Oath.table
  simp only [List.length_map, fold]

private theorem derives_toSurface_reloc {slots : Slots} {slotFn : Nat → Nat}
    {E F : Oath.Env} {ds : Module} {ps : List Terms}
    (agree : ∀ k i, k < ds.length →
      (slotFn i < E.length + k ↔ slots[i]?.getD (E.length + k) < E.length + k))
    (same : ∀ k i, k < ds.length →
      slotFn i < E.length + k → slots[i]?.getD (E.length + k) = slotFn i)
    (h : Derives slots E ds ps F) :
    Oath.Derives E (ds.map (Oath.Declaration.reloc slotFn))
      (ps.map (List.map (Oath.Node.reloc slotFn))) F := by
  induction h with
  | done => exact .done
  | defn k a b c _ ih =>
    rw [localTable_eq_reloc (fun i => by simpa using agree 0 i (Nat.zero_lt_succ _))
      (fun i => by simpa using same 0 i (Nat.zero_lt_succ _))] at a b
    have next := ih
      (fun m i hm => by
        have := agree (m + 1) i (Nat.succ_lt_succ hm)
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 m] using this)
      (fun m i hm hi => by
        have := same (m + 1) i (Nat.succ_lt_succ hm) (by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 m] using hi)
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 m] using this)
    exact .defn (by simp [Oath.Declaration.reloc, k]) (by simpa [Oath.Declaration.reloc] using a)
      b c.toSurface next
  | thm k a b c _ ih =>
    rw [localTable_eq_reloc (fun i => by simpa using agree 0 i (Nat.zero_lt_succ _))
      (fun i => by simpa using same 0 i (Nat.zero_lt_succ _))] at a b
    have next := ih
      (fun m i hm => by
        have := agree (m + 1) i (Nat.succ_lt_succ hm)
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 m] using this)
      (fun m i hm hi => by
        have := same (m + 1) i (Nat.succ_lt_succ hm) (by
          simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 m] using hi)
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 m] using this)
    exact .thm (by simp [Oath.Declaration.reloc, k]) (by simpa [Oath.Declaration.reloc] using a)
      b c.toSurface next

-- Invariant matching `Layout` against the prefix of `Oath.Graph.history`.
private def LayoutMatches (full : Graph) (s : Layout) (base : Nat) : Prop :=
  ∃ hsz : s.ranges.size = s.scopes.size,
  GraphCheck.Earlier s.scopes ∧
  base = Oath.Graph.start full s.scopes.size ∧
  (∀ i (hi : i < s.scopes.size),
    s.ranges[i]'(hsz.symm ▸ hi) = Oath.Graph.addresses full i ∧
    ∃ sc : Oath.Graph.Scope,
      itemAt (Oath.Graph.history (full.take s.scopes.size)) i = some sc ∧
      s.scopes[i] = ⟨sc.imports ++ [i], sc.depth⟩)

private theorem history_append (xs : Graph) (p : Segment) :
    Oath.Graph.history (xs ++ [p]) =
      Oath.Graph.history xs ++ [Oath.Graph.next (Oath.Graph.history xs) p.deps] := by
  simp [Oath.Graph.history, List.foldl_append, Oath.Graph.add]

private theorem history_length (xs : Graph) : (Oath.Graph.history xs).length = xs.length := by
  refine snoc_ind (motive := fun xs => (Oath.Graph.history xs).length = xs.length)
    rfl (fun xs p ih => ?_) xs
  rw [history_append, List.length_append, List.length_singleton, List.length_append,
    List.length_singleton, ih]

private theorem history_prefix (a b : Graph) :
    Oath.Graph.history (a ++ b) =
      Oath.Graph.history a ++ (Oath.Graph.history (a ++ b)).drop a.length := by
  refine snoc_ind (motive := fun b =>
      Oath.Graph.history (a ++ b) =
        Oath.Graph.history a ++ (Oath.Graph.history (a ++ b)).drop a.length)
    (by rw [List.append_nil, ← history_length a, List.drop_length, List.append_nil]) (fun b q ih => ?_) b
  rw [← List.append_assoc, history_append]
  have hl : a.length ≤ (Oath.Graph.history (a ++ b)).length := by
    rw [history_length, List.length_append]; exact Nat.le_add_right _ _
  rw [drop_append_le _ _ hl, ← List.append_assoc]
  exact congrArg (· ++ _) ih

private theorem layout_length (g : Graph) : (Oath.Graph.layout g).length = g.length := by
  unfold Oath.Graph.layout
  rw [Oath.Graph.indexed, List.length_map, List.length_zipIdx]

private theorem itemAt_layout (g : Graph) (i : Nat) (h : i < g.length) :
    ∃ p, itemAt g i = some p ∧
      itemAt (Oath.Graph.layout g) i =
        some ⟨p, Oath.Graph.start g i,
          (((itemAt (Oath.Graph.history g) i).getD default).imports.flatMap (Oath.Graph.addresses g)).toArray⟩ := by
  have hg : itemAt g i = some g[i] := Oath.Index.get h
  refine ⟨g[i], hg, ?_⟩
  unfold Oath.Graph.layout
  rw [Oath.Graph.indexed, Oath.Index.map, itemAt_zipIdx, hg, Nat.zero_add]
  rfl

private theorem drop_itemAt {α : Type} (xs : List α) {i : Nat} (h : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) :=
  List.drop_eq_getElem_cons h

private theorem walk_matches {scopes : GraphCheck.Scopes} {hist : List Oath.Graph.Scope}
    (hrel : ∀ i (hi : i < scopes.size),
      ∃ sc, itemAt hist i = some sc ∧ scopes[i] = ⟨sc.imports ++ [i], sc.depth⟩)
    {deps : List Nat} {acc res : GraphCheck.Scope}
    (hnodup : acc.order.Nodup)
    (hwalk : GraphCheck.Traversal scopes deps acc res) :
    res.order = (acc.order ++ deps.flatMap (Oath.Graph.fromDep hist)).eraseDups ∧
    res.depth = deps.foldl (fun h d => max h (((itemAt hist d).getD default).depth + 1)) acc.depth := by
  induction hwalk with
  | nil =>
    exact ⟨by simpa using (eraseDups_of_nodup nat_beq_iff hnodup).symm, rfl⟩
  | @cons d ds s t u found _ _ ih =>
    have hd : d < scopes.size := (Array.getElem?_eq_some_iff.mp found).1
    have ht : scopes[d] = t := (Array.getElem?_eq_some_iff.mp found).2
    obtain ⟨sc, hsc, hseq⟩ := hrel d hd
    have hdepth : sc.depth = t.depth := congrArg GraphCheck.Scope.depth (hseq.symm.trans ht)
    have hord : sc.imports ++ [d] = t.order := congrArg GraphCheck.Scope.order (hseq.symm.trans ht)
    have hfrom : Oath.Graph.fromDep hist d = t.order := by
      simp [Oath.Graph.fromDep, hsc, hord]
    have hnodup' : (GraphCheck.merge s t).order.Nodup := by
      rw [GraphCheck.merge, ← eraseDups_append_fold s.order t.order hnodup]
      exact nodup_eraseDups nat_beq_iff _
    obtain ⟨o, dp⟩ := ih hnodup'
    refine ⟨?_, ?_⟩
    · rw [o, GraphCheck.merge, ← eraseDups_append_fold s.order t.order hnodup,
        List.flatMap_cons, hfrom, ← List.append_assoc]
      have h1 := eraseDups_append_fold (s.order ++ t.order).eraseDups
        (ds.flatMap (Oath.Graph.fromDep hist)) (nodup_eraseDups nat_beq_iff _)
      have h2 := eraseDups_append_fold s.order
        (t.order ++ ds.flatMap (Oath.Graph.fromDep hist)) hnodup
      rw [List.foldl_append, ← eraseDups_append_fold s.order t.order hnodup] at h2
      rw [List.append_assoc]
      exact h1.trans h2.symm
    · rw [dp, GraphCheck.merge, List.foldl_cons, hsc, Option.getD_some, hdepth]

private theorem max_succ_law (a b : Nat) :
    max (max 1 (a + 1)) (b + 1) = max 1 (max a b + 1) := by
  rw [Nat.max_assoc, Nat.succ_max_succ]

private theorem foldl_max_succ (deps : List Nat) (hist : List Oath.Graph.Scope) (acc : Nat) :
    deps.foldl (fun h d => max h (((itemAt hist d).getD default).depth + 1)) (max 1 (acc + 1)) =
    max 1 (deps.foldl (fun h d => max h ((itemAt hist d).getD default).depth) acc + 1) := by
  induction deps generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons, max_succ_law]
    exact ih _

private theorem derives_len_eq {slots : Slots} {E F : Oath.Env} {ds : Module} {ps : List Terms}
    (h : Derives slots E ds ps F) : F.length = E.length + ds.length := by
  induction h with
  | done => simp
  | defn _ _ _ _ _ ih | thm _ _ _ _ _ ih =>
    simp [List.length_append, ih, Nat.add_assoc, Nat.add_comm 1]

private theorem linked_to_surface {full : Graph} {s : Layout} {E G : Oath.Env} {rest : Graph}
    (pre : Graph)
    (hfull : pre ++ rest = full)
    (hlen : s.scopes.size = pre.length)
    (hm : LayoutMatches full s E.length)
    (hlink : Linked s E rest G) :
    let blocks := (Oath.Graph.layout full).drop pre.length
    Oath.Derives E (blocks.flatMap Oath.Graph.Block.statements)
      (blocks.flatMap Oath.Graph.Block.proofs) G ∧
    (∀ b ∈ blocks, Oath.LocalTables b.slots.size b.part.spec b.part.proofs) ∧
    (∀ p ∈ rest.zipIdx pre.length, decide p.1.deps.Nodup = true ∧ p.1.deps.all (· < p.2) = true) ∧
    (Oath.Graph.history full).all (·.depth ≤ Oath.Graph.maxImportDepth) = true ∧
    (Oath.Graph.history full).getLast?.any (fun sc => sc.imports == List.range (full.length - 1)) = true := by
  induction hlink generalizing pre with
  | @done s E hcomp =>
    have hpre : pre = full := by simpa using hfull
    subst hpre
    have htake_eq : pre.take s.scopes.size = pre := by
      rw [hlen, List.take_length]
    have hdrop : (Oath.Graph.layout pre).drop pre.length = [] :=
      List.drop_eq_nil_of_le (by rw [layout_length]; exact Nat.le_refl _)
    have hall_depth : (Oath.Graph.history pre).all (·.depth ≤ Oath.Graph.maxImportDepth) = true := by
      apply List.all_eq_true.mpr
      intro sc hsc
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hsc
      have hilt : i < (Oath.Graph.history pre).length := hi
      have hisz : i < s.scopes.size := by rw [hlen]; rwa [history_length] at hilt
      obtain ⟨sc', hsc', hseq⟩ := (hm.2.2.2 i hisz).2
      have htake_eq : pre.take s.scopes.size = pre := by
        rw [hlen, List.take_length]
      rw [htake_eq] at hsc'
      have hi' : itemAt (Oath.Graph.history pre) i = some sc := by
        rw [Oath.Index.get hilt, hget]
      have : sc = sc' := Option.some.inj (hi'.symm.trans hsc')
      subst this
      have hb := hm.2.1 i s.scopes[i] (Array.getElem?_eq_getElem hisz)
      have hdp : sc.depth = s.scopes[i].depth := (congrArg GraphCheck.Scope.depth hseq).symm
      rw [hdp]
      exact decide_eq_true hb.1
    have hlast : (Oath.Graph.history pre).getLast?.any (fun sc => sc.imports == List.range (pre.length - 1)) = true := by
      unfold Layout.complete at hcomp
      cases hsz : s.scopes.size with
      | zero => simp [hsz] at hcomp
      | succ k =>
        have hk : k < s.scopes.size := by rw [hsz]; exact Nat.lt_succ_self k
        have hlen_eq : pre.length = k + 1 := hlen.symm.trans hsz
        have hget : s.scopes[s.scopes.size - 1]? = some s.scopes[k] := by
          have : s.scopes.size - 1 = k := by rw [hsz]; exact Nat.add_sub_cancel k 1
          rw [this]
          exact Array.getElem?_eq_getElem hk
        rw [hget, Option.any_some, list_beq_iff nat_beq_iff] at hcomp
        obtain ⟨sc, hsc, hseq⟩ := (hm.2.2.2 k hk).2
        have htake_eq : pre.take s.scopes.size = pre := by rw [hlen, List.take_length]
        rw [htake_eq] at hsc
        have getLast_itemAt : ∀ (xs : List Oath.Graph.Scope), xs.getLast? = itemAt xs (xs.length - 1) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons a as ih =>
            cases as with
            | nil => rfl
            | cons b bs =>
              change (b :: bs).getLast? = itemAt (b :: bs) ((b :: bs).length - 1)
              exact ih
        have hgl : (Oath.Graph.history pre).getLast? = some sc := by
          rw [getLast_itemAt, history_length, hlen_eq, Nat.add_sub_cancel]
          exact hsc
        rw [hgl, Option.any_some, list_beq_iff nat_beq_iff]
        have hord : sc.imports ++ [k] = List.range (k + 1) := by
          have := congrArg GraphCheck.Scope.order hseq
          rw [hcomp, hsz] at this
          exact this.symm
        rw [List.range_succ] at hord
        have := List.append_inj_left' hord rfl
        simpa [hlen_eq] using this
    exact ⟨by simp only [hdrop, List.flatMap_nil]; exact .done, by simp [hdrop], by simp, hall_depth, hlast⟩
  | part hnext hder hrest ih =>
    rename_i E F ps G s p
    unfold Layout.next at hnext
    obtain ⟨scope, hsc_eq, hnext⟩ := Option.bind_eq_some_iff.mp hnext
    cases hnext
    have hpre_take : full.take s.scopes.size = pre := by
      rw [← hfull, hlen]; exact (Oath.Index.take_left (Nat.le_refl _)).trans List.take_length
    have hsc_info := GraphCheck.scope_ok hm.2.1 hsc_eq
    have hdep_nodup : p.deps.Nodup := hsc_info.1.edges
    have hdep_lt : ∀ j ∈ p.deps, j < s.scopes.size := hsc_info.1.prior
    obtain ⟨t, hwalk, hsc_ord⟩ := hsc_info.1.order
    have hrel_pre : ∀ i (hi : i < s.scopes.size),
        ∃ sc, itemAt (Oath.Graph.history (full.take s.scopes.size)) i = some sc ∧
          s.scopes[i] = ⟨sc.imports ++ [i], sc.depth⟩ := fun i hi => (hm.2.2.2 i hi).2
    obtain ⟨hw_ord, hw_dp⟩ := walk_matches hrel_pre List.nodup_nil hwalk
    let hist := Oath.Graph.history pre
    let newSc := Oath.Graph.next hist p.deps
    have hnewSc_eq : scope = ⟨newSc.imports ++ [s.scopes.size], newSc.depth⟩ := by
      have hsc_o : scope.order = newSc.imports ++ [s.scopes.size] := by
        rw [hsc_ord, hw_ord]
        dsimp only [newSc, Oath.Graph.next, hist]
        rw [hpre_take]; rfl
      have hsc_d : scope.depth = newSc.depth := by
        have := congrArg GraphCheck.Scope.depth hsc_ord
        rw [this, hw_dp]
        have hstep := foldl_max_succ p.deps hist 0
        have hdp_eq : newSc.depth =
            max 1 (p.deps.foldl (fun h d => max h ((itemAt hist d).getD default).depth) 0 + 1) := by
          dsimp only [newSc, Oath.Graph.next]
          rw [Nat.add_comm]
          exact (Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le _))).symm
        rw [hdp_eq, hpre_take]
        exact hstep
      cases scope
      simp only at hsc_o hsc_d
      rw [hsc_o, hsc_d]
    have hfull_len : s.scopes.size < full.length := by
      rw [← hfull, List.length_append, hlen]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have hget_p : itemAt full s.scopes.size = some p := by
      rw [← hfull, hlen, Oath.Index.right (Nat.le_refl _), Nat.sub_self]; rfl
    have hnext_take : full.take (s.scopes.size + 1) = pre ++ [p] := by
      rw [Oath.Index.take_next, hpre_take, hget_p]; rfl
    have hlen_F : F.length = E.length + p.spec.length := derives_len_eq hder
    have hm' : LayoutMatches full ⟨s.scopes.push scope, s.ranges.push (List.range' E.length p.spec.length)⟩ F.length := by
      refine ⟨by rw [Array.size_push, Array.size_push, hm.1], hsc_info.2.2, ?_, ?_⟩
      · rw [Array.size_push, hlen_F, hm.2.2.1, Oath.Graph.start, Oath.Graph.start,
          hnext_take, hpre_take, List.map_append, List.sum_append]
        simp
      · intro i hi
        rw [Array.size_push] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
        · obtain ⟨hr, sc, hsc, hseq⟩ := hm.2.2.2 i lt
          refine ⟨by rw [Array.getElem_push_lt (hm.1.symm ▸ lt)]; exact hr, sc, ?_, ?_⟩
          · rw [Array.size_push, hnext_take, history_append]
            rw [hpre_take] at hsc
            have hlt_h : i < (Oath.Graph.history pre).length := by
              rw [history_length, ← hlen]; exact lt
            rw [Oath.Index.left hlt_h]; exact hsc
          · rw [Array.getElem_push_lt lt]; exact hseq
        · refine ⟨?_, newSc, ?_, ?_⟩
          · have heq := @Array.getElem_push_eq _ s.ranges (List.range' E.length p.spec.length)
            simp only [hm.1] at heq
            rw [heq]
            unfold Oath.Graph.addresses
            rw [hget_p, hm.2.2.1]; rfl
          · rw [Array.size_push, hnext_take, history_append, hlen, ← history_length pre]
            exact Oath.Index.last _ _
          · rw [Array.getElem_push_eq]
            exact hnewSc_eq
    have hsplit : full = (pre ++ [p]) ++ ps := by
      rw [← hfull, List.append_assoc]; rfl
    have hsc_full : itemAt (Oath.Graph.history full) s.scopes.size = some newSc := by
      rw [hsplit, history_prefix (pre ++ [p]) ps]
      have hlt_h : s.scopes.size < (Oath.Graph.history (pre ++ [p])).length := by
        rw [history_length, List.length_append, List.length_singleton, hlen]
        exact Nat.lt_succ_self _
      rw [Oath.Index.left hlt_h, history_append, hlen, ← history_length pre]
      exact Oath.Index.last _ _
    let b : Oath.Graph.Block := ⟨p, E.length, (newSc.imports.flatMap (Oath.Graph.addresses full)).toArray⟩
    have hblock_eq : itemAt (Oath.Graph.layout full) s.scopes.size = some b := by
      obtain ⟨q, hq, hlay⟩ := itemAt_layout full s.scopes.size hfull_len
      have hpq : q = p := Option.some.inj (hq.symm.trans hget_p)
      subst hpq
      rw [hlay, ← hm.2.2.1, hsc_full]; rfl
    have hdrop_eq : (Oath.Graph.layout full).drop pre.length =
        b :: (Oath.Graph.layout full).drop (pre ++ [p]).length := by
      have hidx : pre.length = s.scopes.size := hlen.symm
      rw [hidx, List.length_append, List.length_singleton, ← hidx]
      have hlen_l : pre.length < (Oath.Graph.layout full).length := by
        rw [layout_length, hidx]; exact hfull_len
      rw [drop_itemAt (Oath.Graph.layout full) hlen_l]
      have hb_get : (Oath.Graph.layout full)[pre.length] = b := by
        have h1 : itemAt (Oath.Graph.layout full) pre.length = some b := by rwa [hidx]
        exact Option.some.inj ((Oath.Index.get hlen_l).symm.trans h1)
      rw [hb_get]
    have himp_lt : ∀ j ∈ newSc.imports, j < s.scopes.size := by
      intro j hj
      have hmem : j ∈ scope.order := by rw [hnewSc_eq]; exact List.mem_append_left _ hj
      have hb_sc := hsc_info.2.1.2.2 j hmem
      have hno : j ≠ s.scopes.size := by
        intro eq; subst eq
        have hnd : scope.order.Nodup := hsc_info.2.1.2.1
        rw [hnewSc_eq] at hnd
        exact (List.nodup_append.mp hnd).2.2 _ hj _ List.mem_cons_self rfl
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hb_sc) hno
    have haddr_lt : ∀ x ∈ b.slots.toList, x < E.length := by
      intro x hx
      rw [List.toList_toArray] at hx
      obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx
      have hjlt : j < s.scopes.size := himp_lt j hj
      have hj_full : j < full.length := Nat.lt_trans hjlt hfull_len
      have hlen_j : ((itemAt full j).map (·.spec.length)).getD 0 = full[j].spec.length := by
        rw [Oath.Index.get hj_full]; rfl
      rw [Oath.Graph.addresses, hlen_j] at hxj
      have mem_range'_lt : ∀ (a n x : Nat), x ∈ List.range' a n → x < a + n := by
        intro a n x hx
        induction n generalizing a with
        | zero => cases hx
        | succ n ih =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
          · rw [Nat.add_succ, ← Nat.succ_add]; exact ih (a + 1) hx'
      have hlt_x : x < Oath.Graph.start full j + full[j].spec.length :=
        mem_range'_lt _ _ _ hxj
      have hsum_le : Oath.Graph.start full j + full[j].spec.length ≤ Oath.Graph.start full s.scopes.size := by
        unfold Oath.Graph.start
        have h1 : full.take (j + 1) = full.take j ++ [full[j]] := by
          rw [Oath.Index.take_next, Oath.Index.get hj_full]; rfl
        have h2 : ((full.take (j + 1)).map (·.spec.length)).sum =
            ((full.take j).map (·.spec.length)).sum + full[j].spec.length := by
          rw [h1, List.map_append, List.sum_append]; simp
        rw [← h2]
        have take_take_le : ∀ {α : Type} (xs : List α) {m n : Nat}, m ≤ n →
            (xs.take n).take m = xs.take m := by
          intro α xs m n hmn
          induction m generalizing xs n with
          | zero => rfl
          | succ m ihm =>
            cases n with
            | zero => cases hmn
            | succ n =>
              cases xs with
              | nil => rfl
              | cons y ys =>
                exact congrArg (y :: ·) (ihm ys (Nat.le_of_succ_le_succ hmn))
        have hsplit_take : full.take s.scopes.size = full.take (j + 1) ++ (full.take s.scopes.size).drop (j + 1) :=
          (List.take_append_drop (j + 1) (full.take s.scopes.size)).symm.trans (by
            rw [take_take_le full hjlt])
        rw [hsplit_take, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      rw [hm.2.2.1]
      exact Nat.lt_of_lt_of_le hlt_x hsum_le
    have hready : b.ready E.length = true := by
      unfold Oath.Graph.Block.ready
      simp only [Bool.and_eq_true, nat_beq_iff, List.all_eq_true, decide_eq_true_eq, b]
      exact ⟨trivial, haddr_lt⟩
    let ranges' := s.ranges.push (List.range' E.length p.spec.length)
    have hflat_eq : ∀ xs : List Nat, (∀ j ∈ xs, j < s.scopes.size) →
        xs.flatMap (fun i => ranges'[i]?.getD []) = xs.flatMap (Oath.Graph.addresses full) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons j js ihj =>
        simp only [List.flatMap_cons]
        have hjlt := hxs j List.mem_cons_self
        have hrg : ranges'[j]? = some (Oath.Graph.addresses full j) := by
          rw [itemAt_array_push_lt s.ranges _ (hm.1.symm ▸ hjlt),
            Array.getElem?_eq_getElem (hm.1.symm ▸ hjlt), (hm.2.2.2 j hjlt).1]
        rw [hrg, Option.getD_some, ihj (fun k hk => hxs k (List.mem_cons_of_mem _ hk))]
    have hslots_list : (scope.order.flatMap fun i => ranges'[i]?.getD []) =
        b.slots.toList ++ List.range' E.length p.spec.length := by
      rw [hnewSc_eq, List.flatMap_append, List.flatMap_singleton]
      congr 1
      · simp only [b]; exact hflat_eq newSc.imports himp_lt
      · have hrg : ranges'[s.scopes.size]? = some (List.range' E.length p.spec.length) := by
          rw [← hm.1]; exact itemAt_array_push_eq _ _
        rw [hrg]; rfl
    have hagree : ∀ k i, k < p.spec.length →
        (b.slot i < E.length + k ↔
          (scope.order.flatMap fun i => ranges'[i]?.getD []).toArray[i]?.getD (E.length + k) < E.length + k) := by
      intro k i hk
      rw [← Oath.Index.array, List.toList_toArray, hslots_list]
      unfold Oath.Graph.Block.slot
      cases hcmp : decide (i < b.slots.size)
      · have hge : b.slots.size ≤ i := Nat.le_of_not_lt (of_decide_eq_false hcmp)
        have hgeL : b.slots.toList.length ≤ i := by rwa [Array.length_toList]
        rw [Oath.Index.right hgeL, Array.getElem?_eq_none hge, Option.getD_none, Array.length_toList]
        change E.length + (i - b.slots.size) < E.length + k ↔
          (itemAt (List.range' E.length p.spec.length) (i - b.slots.size)).getD (E.length + k) < E.length + k
        cases hcmp2 : decide (i - b.slots.size < p.spec.length)
        · have hge2 : p.spec.length ≤ i - b.slots.size := Nat.le_of_not_lt (of_decide_eq_false hcmp2)
          rw [itemAt_range'_miss E.length p.spec.length _ hge2, Option.getD_none]
          exact iff_of_false
            (Nat.not_lt_of_ge (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt hk) hge2) _))
            (Nat.not_lt_of_ge (Nat.le_refl _))
        · have hlt2 : i - b.slots.size < p.spec.length := of_decide_eq_true hcmp2
          rw [itemAt_range' E.length p.spec.length _ hlt2, Option.getD_some]
      · have h1 : i < b.slots.size := of_decide_eq_true hcmp
        have h1L : i < b.slots.toList.length := by rwa [Array.length_toList]
        have hl := haddr_lt (b.slots[i]'h1) (List.getElem_mem (l := b.slots.toList) h1L)
        rw [Oath.Index.left h1L, Oath.Index.array, Array.getElem?_eq_getElem h1,
          Option.getD_some, Option.getD_some]
    have hsame : ∀ k i, k < p.spec.length →
        b.slot i < E.length + k →
        (scope.order.flatMap fun i => ranges'[i]?.getD []).toArray[i]?.getD (E.length + k) = b.slot i := by
      intro k i hk hlt
      rw [← Oath.Index.array, List.toList_toArray, hslots_list]
      unfold Oath.Graph.Block.slot at hlt ⊢
      cases hcmp : decide (i < b.slots.size)
      · have hge : b.slots.size ≤ i := Nat.le_of_not_lt (of_decide_eq_false hcmp)
        have hgeL : b.slots.toList.length ≤ i := by rwa [Array.length_toList]
        rw [Array.getElem?_eq_none hge, Option.getD_none] at hlt ⊢
        rw [Oath.Index.right hgeL, Array.length_toList]
        have hlt2 : i - b.slots.size < p.spec.length :=
          Nat.lt_trans (Nat.lt_of_add_lt_add_left hlt) hk
        change (itemAt (List.range' E.length p.spec.length) (i - b.slots.size)).getD (E.length + k) =
          E.length + (i - b.slots.size)
        rw [itemAt_range' E.length p.spec.length _ hlt2, Option.getD_some]
      · have h1 : i < b.slots.size := of_decide_eq_true hcmp
        have h1L : i < b.slots.toList.length := by rwa [Array.length_toList]
        rw [Oath.Index.left h1L, Oath.Index.array, Array.getElem?_eq_getElem h1]
        rfl
    have hder_b : Oath.Derives E b.statements b.proofs F :=
      derives_toSurface_reloc hagree hsame hder
    have hloc_b : Oath.LocalTables b.slots.size b.part.spec b.part.proofs :=
      hder_b.tables.reflect (Oath.Graph.Block.bounds hready)
    have hfull' : (pre ++ [p]) ++ ps = full := by rw [List.append_assoc]; exact hfull
    have hlen' : (s.scopes.push scope).size = (pre ++ [p]).length := by
      rw [Array.size_push, List.length_append, List.length_singleton, hlen]
    obtain ⟨hder_rest, hloc_rest, hdeps_rest, hdepth, hlast⟩ := ih (pre ++ [p]) hfull' hlen' hm'
    refine ⟨?_, ?_, ?_, hdepth, hlast⟩
    · rw [hdrop_eq, List.flatMap_cons, List.flatMap_cons]
      exact Derives.append_surface hder_b hder_rest
    · rw [hdrop_eq]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hloc_b
      · exact hloc_rest x hx'
    · intro x hx
      rw [List.zipIdx_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨decide_eq_true hdep_nodup, List.all_eq_true.mpr fun d hd => ?_⟩
        exact decide_eq_true (by rw [← hlen]; exact hdep_lt d hd)
      · exact hdeps_rest x (by simpa [List.length_append, Nat.add_assoc] using hx')

/-- Convert a checked `OathKernel.Dependent.GraphDerivable` judgment into the
    surface `_root_.Oath.GraphDerivable` judgment via `Ty.toSurface`,
    `Checks.toSurface`, and `PrefixOK.toValid`. -/
theorem graphDerivable_toSurface {g : Graph} (h : GraphDerivable g) :
    _root_.Oath.GraphDerivable g := by
  obtain ⟨hbnd, F, hlink⟩ := h
  have hm0 : LayoutMatches g {} 0 :=
    ⟨rfl, fun i _ h => by simp at h, by simp [Oath.Graph.start], fun _ hi => by simp at hi⟩
  obtain ⟨hder, hloc, hdeps, hdepth, hlast⟩ := linked_to_surface [] (by simp) rfl hm0 hlink
  simp only [List.length_nil, List.drop_zero] at hder hloc hdeps
  have hvalid : Oath.Valid F := hder.valid .start
  refine ⟨?_, ?_, F, hvalid, hder⟩
  · unfold Oath.Graph.admissible
    unfold Dependent.bounded at hbnd
    simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_iff] at hbnd
    obtain ⟨⟨⟨⟨⟨⟨⟨hne, hmod⟩, hed⟩, hdec⟩, hnod⟩, hparts⟩, huniq⟩, hlive⟩ := hbnd
    have hzip : g.zipIdx.all (fun (p, i) => decide p.deps.Nodup && p.deps.all (· < i)) = true :=
      List.all_eq_true.mpr fun x hx => by
        obtain ⟨hn, ha⟩ := hdeps x hx
        simp [hn, ha]
    have htop : Oath.Graph.topology g = true := by
      unfold Oath.Graph.topology
      have hhd : (Oath.Graph.history g).all (·.depth ≤ Oath.Graph.maxImportDepth) = true := hdepth
      have hhl : (Oath.Graph.history g).getLast?.any (fun sc => sc.imports == List.range (g.length - 1)) = true := hlast
      simp only [hne, hmod, hed, hzip, hhd, hhl, Bool.and_self, decide_true]
    have hpbnd : g.all (fun p => Oath.bounded p.spec p.proofs) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨q, hq, hlay⟩ := itemAt_layout g i hi
      have hpq : q = p := Option.some.inj (hq.symm.trans (by rw [Oath.Index.get hi, hget]))
      subst hpq
      let blk : Oath.Graph.Block :=
        ⟨q, Oath.Graph.start g i,
          (((itemAt (Oath.Graph.history g) i).getD default).imports.flatMap (Oath.Graph.addresses g)).toArray⟩
      obtain ⟨hlt_l, hb_eq⟩ := Oath.Index.found hlay
      have hbmem : blk ∈ Oath.Graph.layout g := by
        dsimp only [blk]; rw [← hb_eq]; exact List.getElem_mem hlt_l
      have hl := hloc blk hbmem
      have hplen : q.proofs.length ≤ q.spec.length := by
        rw [hl.counts]
        exact List.length_filter_le _ _
      have hpinfo := List.all_eq_true.mp hparts q hp
      simp only [Bool.and_eq_true, nat_beq_iff, decide_eq_true_eq] at hpinfo
      obtain ⟨⟨⟨⟨hpne, hpspec⟩, hpnodes⟩, hplabs⟩, hpnodup⟩ := hpinfo
      unfold Oath.bounded
      have hlab : q.spec.all (fun d => Oath.validLabel d.name) = true :=
        List.all_eq_true.mpr fun d hd => label_to_validLabel (List.all_eq_true.mp hplabs d hd)
      have hnd_bytes : (q.spec.map (fun d => d.name.toUTF8.data.toList.map UInt8.toNat)).Nodup :=
        nodup_of_eraseDups_length (list_beq_iff nat_beq_iff) (by simpa [List.length_map] using hpnodup)
      have hnd_names : (q.spec.map Oath.Declaration.name).Nodup :=
        nodup_of_map (fun s : String => s.toUTF8.data.toList.map UInt8.toNat)
          (by simpa [List.map_map, Function.comp_def] using hnd_bytes)
      have hsum_le : (q.spec.map fun d => d.statement.length + (d.definition.getD []).length).sum +
          (q.proofs.map List.length).sum ≤ 32768 := by
        simpa [Oath.Graph.nodes] using hpnodes
      simp [hpne, hpspec, hplen, hlab, hnd_names, hsum_le]
    have hgnd : (g.map (fun p => (p.deps, p.spec))).Nodup :=
      nodup_of_eraseDups_length (fun a b => by
        cases a; cases b
        change (_ == _ && _ == _) = true ↔ _ = _
        rw [Bool.and_eq_true, list_beq_iff nat_beq_iff, list_beq_iff decl_beq_iff]
        exact ⟨fun ⟨e1, e2⟩ => by rw [e1, e2], fun e => by cases e; exact ⟨rfl, rfl⟩⟩)
        (by simpa [List.length_map] using huniq)
    have hlive_eq : (g.foldlM (fun n (p : Segment) => Oath.Graph.live n p.spec p.proofs) 180).isSome = true := by
      have : (fun n (p : Segment) => Oath.Graph.live n p.spec p.proofs) =
          (fun n (p : Segment) => Dependent.live n p.spec p.proofs) := by
        funext n p; exact live_eq n p.spec p.proofs
      rwa [this]
    simp [htop, hdec, hpbnd, hnod, hgnd, hlive_eq]
  · exact hloc

/-- Soundness of OathKernel.Dependent.replay into the surface `.proof`
    derivation (`_root_.Oath.GraphDerivable`), strictly backed by
    `OathKernel.GraphCheck.checkGraph` with zero residual obligations. -/
theorem replay_derives {g : Graph} {pin proof : Bytes} {budget : Nat}
    (h : (replay g budget pin proof).isSome = true) :
    ∃ e, GraphCheck.checkGraph budget pin proof = some e ∧ e.residual = [] ∧
      _root_.Oath.GraphDerivable g ∧ e.state.batch.ticks ≤ budget := by
  obtain ⟨⟨e,eq,closed,d⟩,_⟩ := Option.isSome_iff_exists.mp h
  exact ⟨e,eq,closed,graphDerivable_toSurface d,(GraphCheck.graph_sound eq).2.2.1⟩

end OathKernel.Dependent
