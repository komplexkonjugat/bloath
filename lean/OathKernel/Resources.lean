import OathKernel.Soundness

/- Logical storage counts only occupied slots. Capacity rounding, input
   buffers, and compiler and runtime temporaries are separate measurements. -/
namespace OathKernel

set_option backward.match.sparseCases false

def Fits (t : Table) := ∀ i, fv t i < 2 ^ 64 ∧ fr t i < 2 ^ 64

theorem fits_empty : Fits #[] := fun _ => ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩

theorem fits_add {t : Table} (m : Fits t) (h : Head) : Fits (add t h) := by
  intro i
  by_cases e : i = t.size
  · rw [e, fv, fr, new_peek]
    change mask t h < 2^64 ∧ relMask t h < 2^64
    constructor
    case right =>
      cases h with
      | probe _ v => exact bits_lt ..
      | all p _ | ex p _ => exact (m p).2
      | hide p v => exact clear_lt (m p).2 v
      | conj p q | disj p q | imp p q => exact union_lt (m p).2 (m q).2
      | _ => exact Nat.zero_lt_succ _
    have fit (j : Nat) := (m j).1
    cases h with
    | bad | nil | top | bot => exact Nat.zero_lt_succ _
    | var i => exact bits_lt 64 (fun j => decide (i = j))
    | left x | right x | atom x _ | probe x _ | hide x _ => exact fit x
    | fork x y | eq x y | conj x y | disj x y | imp x y => exact union_lt (fit x) (fit y)
    | sel x y z => exact union_lt (union_lt (fit x) (fit y)) (fit z)
    | all p j | ex p j => exact clear_lt (fit p) j
    | fold x z s j => exact union_lt (union_lt (fit x) (fit z)) (clear_lt (fit s) j)
  · rw [fv, fr, old_peek e]
    exact m i

variable {ps qs rs : List Row} {t v : Table} {g : Grants} {s : Request}
  {b b' : Book} {r : Row} {z : Nat}

theorem node_count (fit : Fits t) (e : readNodes t ps = some (v, rs)) :
    Fits v ∧ v.size + rs.length = t.size + ps.length := by
  induction ps generalizing t with
  | nil => cases e; exact ⟨fit, rfl⟩
  | cons a ps ih =>
    rw [readNodes] at e
    split at e
    · dsimp only at e
      split at e
      · obtain ⟨m, count⟩ := ih (fits_add fit _) e
        rw [add, Array.size_push, Nat.succ_add] at count
        exact ⟨m, count⟩
      contradiction
    · cases e; exact ⟨fit, rfl⟩

theorem grant_count (h : authorize t g rs = some s) :
    s.grants.size + 1 = g.size + rs.length := by
  induction rs generalizing g with
  | nil => contradiction
  | cons a rs ih =>
    rw [authorize] at h
    split at h
    · split at h
      · have count := ih h
        rwa [Array.size_push, Nat.succ_add] at count
      split at h
      next ok =>
        cases h
        cases rs with
        | nil => rfl
        | cons => cases ok.2.2.2
      contradiction
    contradiction

theorem request_count (h : load ps = some s) :
    Fits s.nodes ∧ s.nodes.size + s.grants.size + 1 = ps.length := by
  unfold load at h
  split at h
  · contradiction
  next t rs e =>
    obtain ⟨fit, count⟩ := node_count fits_empty e
    obtain ⟨_, eq⟩ := authorize_scoped (g := #[]) (by decide) (by simp) h
    have n := grant_count (g := #[]) h
    rw [eq, Nat.add_assoc, n, Array.size_empty, Nat.zero_add]
    rw [Array.size_empty, Nat.zero_add] at count
    exact ⟨fit, count⟩

def Book.size (b : Book) := b.plugs.size + b.facts.size

theorem submit_count (e : submit t g b r = some b') : b'.size = b.size + 1 := by
  unfold submit at e
  split at e
  · split at e
    · contradiction
    · cases e; simp only [Book.size, Array.size_push, Nat.succ_add]
  split at e
  · contradiction
  split at e
  · cases e; simp only [Book.size, Array.size_push, Nat.add_assoc]
  contradiction

theorem book_count (e : rs.foldlM (submit t g) b = some b') :
    b'.size = b.size + rs.length := by
  induction rs generalizing b with
  | nil => cases e; rfl
  | cons a rs ih =>
    rw [List.foldlM_cons] at e
    cases step : submit t g b a with
    | none => rw [step] at e; contradiction
    | some next =>
      rw [step] at e
      rw [ih (b := next) e, submit_count step, Nat.succ_add]
      rfl

structure Storage (s : Request) (qs : List Row) (z : Nat) (n : Nat) : Prop where
  tables : ∃ t rs answer b,
    readNodes s.nodes qs = some (t, rs ++ [answer]) ∧ Fits t ∧
    rs.foldlM (submit t s.grants) {} = some b ∧ finish s b answer = some z ∧
    t.size + s.grants.size + b.size + 2 = n

theorem storage (h : load ps = some s) (ok : verify s qs = some z) :
    Storage s qs z (ps.length + qs.length) := by
  obtain ⟨fit, cnt⟩ := request_count h
  unfold verify at ok
  split at ok
  · contradiction
  next t suffix rd =>
    split at ok
    · contradiction
    next a tail rev =>
      split at ok
      · contradiction
      next b book =>
        have eq := congrArg List.reverse rev
        simp only [List.reverse_reverse, List.reverse_cons] at eq
        rw [eq] at rd
        obtain ⟨room, length⟩ := node_count fit rd
        refine ⟨t, tail.reverse, a, b, rd, room, book, ok, ?_⟩
        have n : b.size = tail.reverse.length := by
          rw [book_count book, show Book.size {} = 0 from rfl, Nat.zero_add]
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at length
        rw [n, Nat.add_right_comm t.size, show (2 : Nat) = 1+1 from rfl,
            ← Nat.add_assoc, Nat.add_right_comm _ s.grants.size,
            length, ← cnt, Nat.add_right_comm s.nodes.size, Nat.add_right_comm _ qs.length,
            Nat.add_right_comm _ s.grants.size]

theorem run_storage {budget : Nat} {pin cert : Bytes} (ok : run budget pin cert = some z) :
    ∃ ps qs s n, pin = statement ps ∧ cert = certificate ps qs ∧
      load ps = some s ∧ Storage s qs z n ∧ n ≤ budget ∧ n ≤ cap ∧ cert.length = 6+13*n := by
  obtain ⟨ps, qs, s, _, _, rfl, rfl, l, k, loadOk, proofOk⟩ := exact_check.mp ok
  exact ⟨ps, qs, s, _, rfl, rfl, loadOk, storage loadOk proofOk, l, k, certificate_length ps qs⟩

end OathKernel
