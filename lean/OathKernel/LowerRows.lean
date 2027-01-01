import OathKernel.VariationRules

/- Count only the unary rule in the appropriate direction. A single row
   can charge at most one layer, whatever its fan-out or number of uses. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

variable {t v : Table} {rs ss ds : List Row} {f : Nat → Nat} {n k i j : Nat}
    {pol : Bool} {g : Grants} {book : Book} {r : Row}

theorem first_ordinary (ok : submit t g {} r = some book) : r.op < 48 := by
  unfold submit at ok
  split at ok
  next lt => exact Nat.lt_trans lt (by decide)
  split at ok <;> try contradiction
  rename_i a h
  unfold infer at h
  split at h
  next eq => rw [eq]; exact of_decide_eq_true rfl
  split at h
  · assumption
  simp at h

theorem charges_start (f : Nat → Nat) (pol : Bool) (ok : rs.foldlM (submit t g) {} = some book)
    (has : book.facts[i]? = some p) : 0 ∈ rs.map (charged f pol) := by
  cases rs with
  | nil => cases ok; simp at has
  | cons r rs =>
    rw [List.foldlM_cons] at ok
    cases step : submit t g {} r with
    | none => rw [step] at ok; contradiction
    | some next =>
      have l := first_ordinary step
      have a : r.op ≠ 56 := Nat.ne_of_lt (Nat.lt_trans l (by decide))
      have b : r.op ≠ 57 := Nat.ne_of_lt (Nat.lt_trans l (by decide))
      cases pol <;> simp [charged,a,b]

theorem remove_item {x y : Nat} {s u : List Nat} (h : x ∈ s ++ y::u) (ne : x ≠ y) :
    x ∈ s ++ u := by
  rw [List.mem_append,List.mem_cons] at h
  exact List.mem_append.mpr (h.imp id (fun e => e.resolve_left ne))

theorem charges_count {l : List Nat} (z : 0 ∈ l) (hits : ∀ i, i < n → i+2 ∈ l) :
    n+1 ≤ l.length := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact False.elim (List.not_mem_nil z)
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨s,u,rfl⟩ := List.append_of_mem (hits n (Nat.lt_succ_self _))
    have a := ih (remove_item z (Nat.zero_ne_add_one _)) (fun i l =>
      remove_item (hits i (Nat.lt_succ_of_lt l)) (Nat.ne_of_lt (Nat.add_lt_add_right l 2)))
    rw [List.length_append] at a
    rw [List.length_append,List.length_cons,Nat.add_succ]
    exact Nat.succ_le_succ a

def Affected (t : Table) (f : Nat → Nat) (pol : Bool) (k a b : Nat) :=
  ∃ ω, ∀ v d, Varies f k pol t v → Model ω v d → ¬ Entails d a b

theorem nat_member (x : Nat) (s : List Nat) : x ∈ s ∨ x ∉ s := by
  induction s with
  | nil => exact .inr List.not_mem_nil
  | cons y ys ih =>
    by_cases e : x = y
    · exact .inl (List.mem_cons.mpr (.inl e))
    exact ih.imp (List.mem_cons_of_mem _) (fun h a => h ((List.mem_cons.mp a).resolve_left e))

theorem necessary_charge {a b : Nat} (read : readNodes #[] ds = some (t,[]))
    (num : Numbered t f) (size : g.size ≤ 64)
    (ok : rs.foldlM (submit t g) {} = some book)
    (has : book.facts[j]? = some ⟨a,b,0⟩) (hit : Affected t f pol k a b) :
    k+2 ∈ rs.map (charged f pol) := by
  obtain ⟨ω,breaks⟩ := hit
  obtain ⟨v,d,e,m⟩ := variations f k pol ω read
  rcases nat_member (k+2) (rs.map (charged f pol)) with seen|seen
  · exact seen
  exact False.elim (breaks v d e m (e.conclusion num m size seen ok has))

theorem layer_lower {a b : Nat} (read : readNodes #[] ds = some (t,[]))
    (num : Numbered t f) (size : g.size ≤ 64)
    (ok : rs.foldlM (submit t g) {} = some book)
    (has : book.facts[j]? = some ⟨a,b,0⟩)
    (all : ∀ k, k < n → Affected t f pol k a b) : n+1 ≤ rs.length := by
  have h := charges_count (charges_start f pol ok has)
    (fun k lt => necessary_charge read num size ok has (all k lt))
  rwa [List.length_map] at h

theorem Derives.lower {pin : Bytes} {a b s m : Nat}
    (d : Derives t g a b 0 m) (req : request pin = some (goal t g a b s))
    (all : ∀ v ds f, readNodes t ds = some (v,[]) → Numbered v f →
      ∀ k, k < n → Affected v f pol k a b) : n+1 ≤ m := by
  obtain ⟨ds,rs,v,o,j,_,_,extra,log,has,rfl⟩ := d
  obtain ⟨ps,_,_,_,_,read,_⟩ := pin_parts req
  have combined := append_read read extra
  have first : Numbered #[] (fun _ => 0) := fun _ h => False.elim (Nat.not_lt_zero _ h)
  obtain ⟨f,num⟩ := read_numbered first (empty_model (fun _ _ => False)) combined
  exact Nat.le_trans (layer_lower combined num (request_good req).1.size log has
    (all v ds f extra num)) (Nat.le_add_left ..)

end OathKernel
