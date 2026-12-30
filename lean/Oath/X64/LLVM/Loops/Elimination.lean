import Oath.X64.LLVM.Loops.Progress

/- A Proved field is an obligation, including in an object offered on
   its own. Cover every source prefix, even the interior of a segment,
   to recover the precondition of every reachable Proved instruction.
   The batch theorem additionally relates the edited and original bytes. -/
namespace Oath.X64.LLVM.Loops
open Oath.BIR.Generic (Code Config Wide Execution dispatch fetch point Precondition Reachable
  promote execute_rewrite fetch_rewrite replacement)
open Oath.Ground (Path)
open Arch
open Replay (Host)
set_option backward.match.sparseCases false

variable {b : World} {h : Host} {a : ABI} {s : Replay.State} {id : Nat} {p : Code}
  {i j : Config} {mode : BIR.Mode} {d : Loop} {x : Point}

def Covered (p : Code) (b : World) (h : Host) (id : Nat) (a : ABI)
    (mode : BIR.Mode) (d : Loop) (x : Point) (i : Config) :=
  ∃ n j s, Path (Pulse p) i n j ∧ Linked b h id a mode d x s j

theorem Verified.forward (v : Verified b h p id a d x)
    (r : Covered p b h id a mode d x i) :
    (∃ o, Source.sees mode i o) ∨ ∃ j, Pulse p i j ∧ Covered p b h id a mode d x j := by
  obtain ⟨_,_,s,path,rel⟩ := r
  rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,first,tail⟩
  · suffices ∀ n t, Linked b h id a mode d x t i → rank b h d t i < n →
        (∃ o, Source.sees mode i o) ∨ ∃ j, Pulse p i j ∧ Covered p b h id a mode d x j from
      this _ _ rel (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => exact fun _ _ z => False.elim (Nat.not_lt_zero _ z)
    | succ n ih =>
      intro t r lt
      cases live : t.done with
      | true =>
        obtain ⟨_,_,_,_,seen⟩ := r.exit live
        exact .inl ⟨_,seen⟩
      | false =>
        obtain ⟨q,_,_,_,step,after,drop⟩ := v.next r live
        rcases Ground.first step with ⟨z,rfl⟩|⟨_,_,move,rest⟩
        · exact ih q after (Nat.lt_of_lt_of_le (drop z) (Nat.le_of_lt_succ lt))
        exact .inr ⟨_,move,_,_,_,rest,after⟩
  exact .inr ⟨_,first,_,_,_,tail,rel⟩

theorem Verified.covers (v : Verified b h p id a d x) (r : Linked b h id a mode d x s i)
    (visit : Reachable p i j) : Covered p b h id a mode d x j := by
  induction visit with
  | start => exact ⟨0,_,_,.nil,r⟩
  | step _ e ih =>
    rcases v.forward ih with ⟨_,seen⟩|⟨_,first,tail⟩
    · obtain ⟨_,_,_,rfl⟩ := observed seen
      obtain ⟨ans,_⟩ := e
      exact nomatch ans
    exact (first.only e).symm ▸ tail

def Authorized (p : Code) (entry : Config) :=
  ∀ s w, Reachable p entry (.run s,w) → ∀ u c, fetch p (point s) = some u →
    u.action = .guard c .proved → Precondition c s w.memory

theorem Verified.authorized (v : Verified b h p id a d x) (r : Linked b h id a mode d x s i) :
    Authorized p i := by
  intro t w visit ins check get act
  rcases v.forward (v.covers r visit) with ⟨_,seen⟩|⟨j,move,after⟩
  · contradiction
  obtain ⟨_,_,_,_,eq,next,rfl⟩ := move.packet
  cases eq
  simp only [dispatch,get,BIR.Generic.execute,act] at next
  have good := (v.forward after).imp_right fun ⟨k,e,_⟩ =>
    (show ∃ k, advance p _ = some k from ⟨k,e.2⟩)
  cases eq : check.eval t w.memory with
  | some a =>
    cases a with
    | ok => exact ⟨_,eq⟩
    | error =>
      simp only [BIR.Generic.checked,BIR.Generic.checked.resolve,eq,ite_true,BIR.Generic.finish] at next
      cases next
      rcases good with ⟨o,bad⟩|⟨_,bad⟩ <;> contradiction
  | none =>
    cases check <;> simp only [BIR.Generic.checked,BIR.Generic.checked.resolve,eq,BIR.Generic.finish] at next
    all_goals cases next
    all_goals rcases good with ⟨o,bad⟩|⟨_,bad⟩ <;> contradiction

-- Transport the prefix from the original, in program order. A proof
-- about the edited program cannot justify skipping an earlier visit.
theorem elimination (auth : Authorized (BIR.Generic.rewrite p sites) i) :
    BIR.Generic.Safe p sites i := by
  have localSafe {s w} (r : Reachable (BIR.Generic.rewrite p sites) i (.run s,w))
      (mem : point s ∈ sites) {u c} (get : fetch p (point s) = some u)
      (act : u.action = .guard c .checked) : Precondition c s w.memory := by
    apply auth s w r (promote u) c
    · rw [fetch_rewrite,get,Option.map_some,BIR.Generic.select,ite_eq_left mem]
    · simp only [promote,act]
  have lift {j} (r : Reachable p i j) : Reachable (BIR.Generic.rewrite p sites) i j := by
    induction r with
    | start => exact .start
    | @step i j _ edge ih =>
      refine .step ih ?_
      have same : dispatch (BIR.Generic.rewrite p sites) i = dispatch p i := by
        obtain ⟨ctl,w⟩ := i
        cases ctl with
        | stop => rfl
        | run s =>
          simp only [dispatch,fetch_rewrite]
          cases get : fetch p (point s) with
          | none => rfl
          | some u =>
            simp only [Option.map_some,BIR.Generic.select,execute_rewrite]
            split
            · next mem =>
              cases act : u.action with
              | guard c tag =>
                cases tag with
                | checked =>
                  simp only [promote,BIR.Generic.execute,act]
                  exact replacement (localSafe ih mem get act) u.origin
                | _ => simp only [promote,act]; rfl
              | _ => simp only [promote,act]; rfl
            · rfl
      unfold BIR.Generic.Step
      rw [same]
      exact edge
  rintro k mem s w ⟨r,rfl⟩ u c hit act
  exact localSafe (lift r) mem hit act

end Oath.X64.LLVM.Loops
