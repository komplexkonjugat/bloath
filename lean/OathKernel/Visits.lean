import OathKernel.Calls

/- Upper bound: tabulate just the calls exposed by each first entry
   using one fewer round, then apply one ordinary depth-k+1 interface. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 800000
open Tree

def rounds (k m : Nat) := List.replicate m k

def visitClass (k m : Nat) (F : Operator) :=
  ∃ c, visits 0 c ≤ m ∧ ∀ p x, rootEval true (k+1) p c x ↔ F p x

variable {k m : Nat} {w : List Nat} {F G : Operator} {a c : Tree}

theorem Level.pack (p : Level w F) (q : Level w G) :
    Level w (fun z => packPred (F z) (G z)) := by
  obtain ⟨_,u,rfl⟩ := (factor ..).mp p
  obtain ⟨_,v,rfl⟩ := (factor ..).mp q
  exact (factor ..).mpr ⟨_,u.pack v,rfl⟩

theorem Level.excerpts (l : List Tree)
    (code : ∀ a ∈ l, Level w (fun z => rootEval true (k+1) z a)) :
    Level w (OathKernel.excerpts k l) := by
  induction l with
  | nil => exact Slice.bot.congr (by simp [OathKernel.excerpts])
  | cons a l ih =>
    have tag : Level w (fun _ x => x.left = a) := Slice.eq Routed.input.left (.constant a)
    have tail := ih (fun u m => code u (.tail _ m))
    have head := code _ List.mem_cons_self
    apply (Slice.or (Slice.and tag (Slice.pull head Routed.input.right)) tail).congr
    intro p x
    simp [OathKernel.excerpts]

theorem Level.ask (p : Level w (OathKernel.excerpts k (calls 0 a))) :
    Level (k::w) (fun z => enterAt true (evaluate true a) (k+1) (baseScope z)) := by
  have cur : Readable baseScope (fun z => z) := .current
  have body : Describes (k+1) (fun z x => lowerTest true k (first z) (rest z) a x) :=
    (base_slice ..).mp ((represent_lower true k k (b := false)
      (fun f g v => represent_equations true k k (Nat.le_refl _) f g v)
      cur.first cur.rest).pull ((Routed.constant a).pair .input))
  have t := (factor_stage k w _).mpr ⟨_,_,body,(Level.id w).pack p,rfl⟩
  exact Slice.congr t (fun z x => excerpt_step k z a x)

theorem level_visits (k m : Nat) (c : Tree) (le : visits 0 c ≤ m) :
    Level (rounds k m) (fun z => rootEval true (k+1) z c) := by
  suffices ∀ m c, visits 0 c ≤ m → Level (rounds k m) (fun z => rootEval true (k+1) z c)
    from this m c le
  clear c le m
  intro m
  induction m using Nat.rec with
  | zero =>
    intro c le
    apply Level.zero.mpr
    apply (base_slice ..).mp
    refine ⟨c,fun z x => ?_⟩
    have eq : evaluate false c 0 (baseScope z) = evaluate true c (k+1) (baseScope z) := by
      induction c using classify.induct with
      | case1 | case2 => rfl
      | case3 op a b ih₁ ih₂ =>
        rw [visits] at le
        rw [evaluate,evaluate]
        split at le
        · exact False.elim (Nat.not_lt_zero _ le)
        next d =>
          split at le
          next u =>
            rw [u]
            funext y
            simp [combine,binaryCase,key,baseScope,leaveAt,query,zeroPred]
          next u =>
            split at le
            next r =>
              rw [ih₂ le,r]
              funext y; simp [combine,binaryCase,key]
            rw [ih₁ (Nat.max_le.mp le).1,ih₂ (Nat.max_le.mp le).2]
            funext y
            simp only [combine,binaryCase,d,u,false_and,or_false]
    rw [eq]; rfl
  | succ m prev =>
    intro c le
    induction c using classify.induct with
    | case1 => exact Slice.bot
    | case2 op =>
      have tag (a : Nat) : Level (rounds k (m+1)) (fun _ _ => op = key a) :=
        Slice.eq (.constant op) (.constant _)
      exact Slice.or (Slice.and (tag 0) (.eq Routed.input.left Routed.input.right))
        (Slice.and (tag 1) (Level.id _))
    | case3 op a d ih₁ ih₂ =>
      rw [visits] at le
      split at le
      next eq =>
        have h := Nat.le_of_succ_le_succ le
        have prevCalls := Level.excerpts (k := k) (calls 0 a)
          (fun u e => prev u (Nat.le_trans (call_bound e) h))
        apply Slice.congr (Level.ask prevCalls)
        intro z x
        rw [eq]
        simp [rootEval,evaluate,combine,binaryCase,key,baseScope]
      next not6 =>
        split at le
        next eq =>
          apply Slice.congr Slice.bot
          intro z x
          rw [eq]
          simp [rootEval,evaluate,combine,binaryCase,key,leaveAt,query,zeroPred]
        next not7 =>
          split at le
          next eq =>
            apply Slice.congr (Slice.pull (ih₂ le) (f := route a) ⟨a,fun _ => rfl⟩)
            intro z x
            rw [eq]
            simp [rootEval,evaluate,combine,binaryCase,key]
          next not5 =>
            have tag (a : Nat) : Slice false 0 (over (tower (rounds k (m+1)))) (fun _ _ => op = key a) :=
              .eq (.constant op) (.constant _)
            have l := ih₁ (Nat.max_le.mp le).1
            have r := ih₂ (Nat.max_le.mp le).2
            have out := ((tag 0).and (Slice.and l r)).or (((tag 1).and (Slice.or l r)).or
              (((tag 2).and (Slice.imp l r)).or
                (((tag 3).and (Slice.all l)).or ((tag 4).and (Slice.ex l)))))
            apply out.congr
            intro z x
            simp only [rootEval,evaluate,combine,binaryCase,not5,not6,not7,false_and,or_false]

theorem visits_upper (h : visitClass k m F) : Level (rounds k m) F := by
  obtain ⟨c,le,e⟩ := h
  exact Slice.congr (level_visits k m c le) e

end OathKernel
