import OathKernel.Reductions

/- A run of the deterministic machine from the closed length expression
   ends at zero with exactly the charges of the grouped judgment. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {s r z : Focus} {t a u b n : Nat} {ks : List RecArgs}
  {h : Option NatCall} {x : NatCall}

theorem Micro.nextRun (p : Micro s r t a) (q : Micro r z u b) :
    Micro s z (t+u) (a+b) := by
  rw [Nat.add_comm t,Nat.add_comm a]
  exact p.thenRun q

theorem Micro.prefix (num u b : Nat) (p : Micro r z t a)
    (e : stepsCall num s = some (r,u,b)) : Micro s z (t+u) (a+b) :=
  (steps_run num e).thenRun p

def returnCall (h : Option NatCall) (ks : List RecArgs) :=
  Focus.result (h.map NatCall.raw) ks

theorem Weak.unroll (p : Weak x h t a) (ks : List RecArgs) :
    Micro (enterCall x.raw ks) (returnCall h ks) t a := by
  induction p generalizing ks with
  | zero => exact steps_run 1 rfl
  | succ => exact steps_run 2 rfl
  | alias _ ih => exact Micro.prefix 1 1 0 (ih ks) rfl
  | plus _ ih => exact Micro.prefix 5 22 3 (ih ks) rfl
  | drain _ ih => exact Micro.prefix 3 18 1 (ih ks) rfl
  | @addZ x y h t a u b _ _ ih rest =>
    let f : RecArgs := ⟨.motive,y.raw,.plusStep⟩
    refine Micro.prefix 5 5 0 ((ih (f::ks)).nextRun ?_) rfl
    exact Micro.prefix 1 0 0 (rest ks) rfl
  | @addS x y v t a _ ih =>
    let f : RecArgs := ⟨.motive,y.raw,.plusStep⟩
    change Micro _ _ (t+9+5) (a+8+0)
    refine Micro.prefix 5 5 0 ((ih (f::ks)).nextRun ?_) rfl
    exact steps_run 7 rfl
  | @powerZ x t a _ ih =>
    let f : RecArgs := ⟨.motive,.inc (.atom 1),.twiceStep⟩
    change Micro _ _ (t+2+5) (a+0+0)
    refine Micro.prefix 5 5 0 ((ih (f::ks)).nextRun (b := 0) ?_) rfl
    exact steps_run 3 rfl
  | @powerS x v h t a u b _ _ ih rest =>
    let f : RecArgs := ⟨.motive,.inc (.atom 1),.twiceStep⟩
    change Micro _ _ (t+u+9+5) (a+b+9+0)
    rw [Nat.add_assoc t u,Nat.add_assoc a b]
    refine Micro.prefix 5 5 0 ((ih (f::ks)).nextRun ?_) rfl
    exact Micro.prefix 5 9 9 (rest ks) rfl
  | @drainZ x t a _ ih =>
    let f : RecArgs := ⟨.motive,.atom 1,.dropStep⟩
    change Micro _ _ (t+1+5) (a+0+0)
    refine Micro.prefix 5 5 0 ((ih (f::ks)).nextRun (b := 0) ?_) rfl
    exact steps_run 2 rfl
  | @drainS x v t a u b _ _ ih rest =>
    let f : RecArgs := ⟨.motive,.atom 1,.dropStep⟩
    change Micro _ _ (t+u+5+5) (a+b+7+0)
    rw [Nat.add_assoc t u,Nat.add_assoc a b]
    refine Micro.prefix 5 5 0 ((ih (f::ks)).nextRun ?_) rfl
    exact Micro.prefix 5 5 7 (rest ks) rfl

def ReducesIndex (v : DB) (t a : Nat) :=
  Micro (enterCall v []) (.result none []) t a

theorem Weak.exact (e : Weak x none u b) : ReducesIndex x.raw t a ↔ Weak x none t a := by
  refine ⟨fun p => ?_,fun h => h.unroll []⟩
  obtain ⟨_,rfl,rfl⟩ := Micro.unique p (e.unroll []) rfl rfl
  exact e

theorem raw_power (n t a : Nat) : ReducesIndex (powerIndex n).raw t a ↔
    t+18 = 2^n*(62+n*7) ∧ a+11 = 2^n*(19+n*4) := by
  obtain ⟨_,_,s,_⟩ := power_spine n
  exact s.index.exact.trans (power_exact ..)

theorem raw_literal (n t a : Nat) :
    ReducesIndex (NatCall.drain (.alias (literalCall n))).raw t a ↔
      t = n*12+26 ∧ a = n*7+1 :=
  (literal_spine n).index.exact.trans (literal_exact ..)

theorem raw_capacity (n prior limit : Nat) :
    (∃ t a, ReducesIndex (powerIndex n).raw t a ∧ prior+a ≤ limit) ↔
      prior+2^n*(19+n*4) ≤ limit+11 := by
  simp only [raw_power,← power_exact]
  exact fits_index n prior limit

end OathKernel
