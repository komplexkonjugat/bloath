import OathKernel.Realization

/- A family of proposals, with no validity premise in the checker.
   The proof uses two local definitions and forgets both. Inspecting
   them before elimination identifies the relation they determine. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {F C : Operator} {u v : List Nat} {n i : Nat} {rs : List Row}

def tracks (F : Operator) (rs : List Row) (i : Nat) :=
  let k := 298+rs.length
  ∃ t, readNodes genericBase (rs ++ defineAt k i) = some (t,[]) ∧
    ∀ ω d, Model ω t d → ∀ ρ R,
      (∃ Q, (d (k+3) (bindRel ρ 62 Q)).2 ∧
        (d 295 (bindRel (bindRel ρ 62 Q) 63 R)).2) ↔
      R = F (ω 0) ∧ ServiceCoupling ω R

theorem WitnessProof.proposal (w : WitnessProof F rs i) :
    tracks (fun p => restrictCode p (F p)) rs i := by
  obtain ⟨t,_,e,_,_,_,_,read,_⟩ := w
  refine ⟨t,e,fun ω d m ρ R => ?_⟩
  have pair (Q : Predicate) :
      (d (298+rs.length+3) (bindRel ρ 62 Q)).2 ∧
      (d 295 (bindRel (bindRel ρ 62 Q) 63 R)).2 ↔
      Q = F (ω 0) ∧ R = restrictCode (ω 0) Q ∧ ServiceCoupling ω R :=
    and_congr (read ω d m _).1 (read ω d m _).2
  constructor
  · rintro ⟨Q,h⟩
    obtain ⟨rfl,a⟩ := (pair Q).mp h
    exact a
  exact fun h => ⟨_,(pair _).mpr ⟨rfl,h⟩⟩

theorem WitnessProof.valid (w : WitnessProof F rs i)
    (ok : ∀ ω, ServiceCoupling ω (F (ω 0))) : tracks F rs i := by
  have e : (fun p => restrictCode p (F p)) = F := funext fun p =>
    restrict_fixed ((stable_iff (fun _ => p) _).mpr (ok _))
  rw [← e]
  exact w.proposal

theorem WitnessProof.wire (w : WitnessProof F rs i) (fit : rs.length+821 ≤ cap) :
    check (rs.length+821) (statement couplingPin)
      (certificate couplingPin (serviceRows rs i)) = .closed ∧
    (statement couplingPin).length = 756 ∧
    (certificate couplingPin (serviceRows rs i)).length = 6+13*(rs.length+821) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,wire⟩ := w
  exact ⟨wire fit,by rw [statement_length]; rfl,by rw [certificate_length,service_count]⟩

theorem native_witness (h : Describes n F) :
    ∃ rs t i, Block 2 genericBase rs t ∧ Limited false [] n t i ∧ WitnessProof F rs i := by
  obtain ⟨rs,t,i,b,q⟩ := two_registers h genericBase
  have read := b.more []
  rw [List.append_nil,readNodes] at read
  refine ⟨rs,t,i,b,q.now.rank,service_build read ?_ q.now.typed (q.now.scope 62 (by simp))
    (fun _ _ m => q.now.reads m)⟩
  intro fit
  apply b.small
  rw [generic_size,Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_left (by decide : 298 ≤ 821) _) fit

theorem stage_bound (u : List Nat) : ∃ k, ∀ j ∈ u, j < k := by
  induction u with
  | nil => exact ⟨0,by simp⟩
  | cons i u ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max (i+1) k,fun j e => ?_⟩
    rcases List.mem_cons.mp e with rfl|a
    · exact Nat.le_max_left ..
    exact Nat.lt_of_lt_of_le (h _ a) (Nat.le_max_right ..)

theorem realized_coupling (h : Level u F) (ok : ∀ ω, ServiceCoupling ω (F (ω 0))) :
    ∃ rs i, WitnessProof F rs i ∧ tracks F rs i := by
  obtain ⟨n,b⟩ := stage_bound u
  obtain ⟨_,_,_,_,_,w⟩ := native_witness ((single_level ..).mp (below_stage b F h))
  exact ⟨_,_,w,w.valid ok⟩

def servesProofs (u : List Nat) (C : Operator) (p : Predicate) :=
  ∀ F, Level u F → (∀ ω, ServiceCoupling ω (F (ω 0))) →
    ∀ rs i, WitnessProof F rs i → tracks F rs i →
    ∃ c, ∀ x t, catalogued C p c (.fork x t) ↔ F p (.fork x t)

theorem proof_directory (u v : List Nat) (p : Predicate) :
    (∃ C, Level v C ∧ ValidFamily C ∧ servesProofs u C p) ↔ lowerWord u v := by
  rw [← directory_rank u v p]
  constructor
  · rintro ⟨C,a,valid,cover⟩
    refine ⟨C,a,valid,fun F h ok => ?_⟩
    obtain ⟨rs,i,t,r⟩ := realized_coupling h ok
    exact cover F h ok rs i t r
  rintro ⟨C,a,valid,cover⟩
  exact ⟨C,a,valid,fun F h ok _ _ _ _ => cover F h ok⟩

end OathKernel
