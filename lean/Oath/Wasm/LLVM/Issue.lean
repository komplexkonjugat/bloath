import Oath.Wasm.LLVM.Handler
import Oath.Wasm.LLVM.Progress

namespace Oath.Wasm.LLVM
open GroundProgress
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def Edge.ready (s : W) : Edge → Bool
  | .next u => Plan.fits s.out (u.eval blank)
  | .fork _ a b => Plan.fits s.out (a.eval blank) && Plan.fits s.out (b.eval blank)
  | .produce u f x =>
    (Plan.produce (u.cursor blank) f (floatType f) x.hi).ready s.out
  | .returned v => (Edge.returned v |>.plan s blank).ready s.out
  | .trap => (Edge.trap.plan s blank).ready s.out

theorem W.fits (out : Types) (s : W) (ρ : Env) :
    Plan.fits out (s.eval ρ) = Plan.fits out (s.eval blank) := by
  rw [Plan.fits,Plan.fits,W.uniform _ ρ blank]; rfl

theorem Edge.ready_eval {s : W} {e : Edge} (h : e.ready s) (ρ : Env) :
    (e.plan s ρ).ready s.out := by
  cases e with
  | next u => exact (u.fits s.out ρ).trans h
  | fork x a b =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    rw [plan]
    split
    · exact (a.fits s.out ρ).trans l
    · exact (b.fits s.out ρ).trans r
  | produce u f x =>
    obtain ⟨ok,lt⟩ := Bool.and_eq_true_iff.mp h
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,decide_eq_true (E.small ρ (of_decide_eq_true lt))⟩
    have same := callers_uniform (u.frame::u.callers) ρ blank u.store.module u.out [floatType f]
    simp only [List.map_cons] at same
    simp only [W.cursor,same]
    exact ok
  | returned | trap => exact h

def W.issueAt (s : W) (op : Instr) : Build fun e : Edge => ∀ ρ,
    issue ((s.code (op::s.frame.code)).eval ρ) = some (e.plan s ρ) := do
  let e ← s.step op
  let pre := s.code (op::s.frame.code)
  if h : s.store.poisoned = false ∧ (pre.eval blank).typed = true ∧ e.val.ready s = true then
    return ⟨e.val,by
      intro ρ
      have raw : dispatch (pre.eval ρ) = some (e.val.plan s ρ) := by
        have healthy : (pre.eval ρ).store.poisoned = false := h.1
        rw [dispatch,healthy]
        exact e.property ρ
      have typed := (pre.uniform ρ blank).trans h.2.1
      change issue (pre.eval ρ) = _
      rw [issue,ite_eq_left typed]
      exact Option.filter_eq_some_iff.mpr ⟨raw,e.val.ready_eval h.2.2 ρ⟩⟩
  else none

structure Root where
  spec : Spec
  src : B
  owner : src.id = spec.id
  inputs : ∀ ρ i a, src.eval (E.extend ρ i a) = src.eval ρ

-- The scalar and vector visitors prove their continuation for every
-- quiet reply. Project each real step into that set when applying the
-- continuation. This implication is one-way and local to LLVM proofs.
scoped instance {p : Plan} {u : State} {rules : BIR.Generic.FP → Requirements} :
    CoeOut (Plan.Resume rules p u) (p.Next u) := ⟨Plan.Resume.covered⟩

namespace Root

def Accept (p : Root) (n : Nat) (l : Log) (Γ : Facts) (s : W) :=
  ∀ ρ, TrueAt Γ ρ → ∀ mode, Cover p.spec (p.src.start ρ mode) ⟨n,l,s.eval ρ⟩

def Continue (p : Root) (n : Nat) (l : Log) (Γ : Facts) (s : W) (e : Edge) :=
  ∀ ρ, TrueAt Γ ρ → ∀ mode u, (e.plan s ρ).Next u →
    Cover p.spec (p.src.start ρ mode) ⟨n,l,u⟩

theorem issue_step {p : Root} {n : Nat} {l : Log} {Γ : Facts} {s : W} {op : Instr} {e : Edge}
    (h : ∀ ρ, issue ((s.code (op::s.frame.code)).eval ρ) = some (e.plan s ρ))
    (k : p.Continue n (l.note op s.store) Γ s e) :
    p.Accept (n+1) l Γ (s.code (op::s.frame.code)) := by
  intro ρ ok mode
  apply Cover.step (Nat.succ_pos n) rfl
  · exact ⟨_,_,h ρ,Plan.canonical_next (issued (h ρ)).2.2⟩
  · rintro u ⟨q,eq,next⟩
    cases Option.some.inj (eq.symm.trans (h ρ))
    exact k ρ ok mode u next.covered

def finish (p : Root) (n : Nat) (l : Log) (Γ : Facts) (s : W) (v : V) :
    Check (p.Continue n l Γ s (.returned v)) := do
  let r ← B.replay p.spec.code Γ (p.spec.code.length+1) p.src
  if h : r.val = Result.word v.e ∧ v.ty = p.spec.result ∧ v.e.hi < 2^v.ty.width ∧
      s.store.poisoned = false ∧ l.wrote = false then
    return ⟨by
      intro ρ ok mode u next
      cases next
      obtain ⟨t,j,path,id⟩ := r.property ρ ok mode
      rw [h.1] at path
      refine .stop rfl ⟨j,_,path,t.eval ρ,_,rfl,id.trans p.owner,
        .inl ⟨v.e.eval ρ,rfl,?_,?_,h.2.2.2⟩⟩
      · rw [← h.2.1]; exact E.small ρ h.2.2.1
      · rw [← h.2.1]; rfl⟩
  else none

def fault (p : Root) (n : Nat) (l : Log) (Γ : Facts) (s : W) :
    Check (p.Continue n l Γ s .trap) := do
  let r ← B.replay p.spec.code Γ (p.spec.code.length+1) p.src
  match eq : r.val,mem : s.store.memory with
  | .trap k o,some m =>
    let a := p.spec.base
    let recd := p.spec.record k o
    if h : k < 9 ∧ (l.windows.any fun w => decide (w = (recd.stores a).reverse)) = true ∧
        0 < p.spec.physical ∧ s.store.stores = retiredLog a recd ∧
        m.record a = some recd.words ∧ m.load (a+16) 4 = some 2 then
      return ⟨by
        intro ρ ok mode u next
        cases next
        obtain ⟨t,j,path,id⟩ := r.property ρ ok mode
        rw [eq] at path
        obtain ⟨window,seen,w⟩ := List.any_eq_true.mp h.2.1
        rw [of_decide_eq_true w] at seen
        exact .stop rfl ⟨j,_,path,t.eval ρ,_,rfl,id.trans p.owner,
          .inr ⟨k,o,rfl,rfl,rfl,h.1,h.2.2.1,seen,h.2.2.2.1,m,mem,h.2.2.2.2⟩⟩⟩
    else none
  | _,_ => none

theorem produced {p : Root} {n : Nat} {l : Log} {Γ : Facts} {s u : W}
    {f : BIR.Generic.FP} {x : E}
    (h : Γ.all (Fact.fresh Γ.length) ∧ u.fresh Γ.length ∧ x.fresh Γ.length ∧ x.hi < 2^f.width)
    (rest : p.Accept n l (.produced f x Γ.length::Γ) (u.push ⟨floatType f,.reply f Γ.length⟩)) :
    p.Continue n l Γ s (.produce u f x) := by
  intro ρ ok mode v next
  cases next with
  | @produced _ _ _ a _ choice =>
    have reply := (scalar_choice f (E.small ρ h.2.2.2)).mp choice
    have bound : a < 2^f.width := by
      have ty : (floatType f).width = f.width := by cases f <;> rfl
      rw [← ty]; exact choice.1
    have more := ok.extend h.1 h.2.2.1 bound reply
    have cont := rest _ more mode
    have same : p.src.start (E.extend ρ Γ.length a) mode = p.src.start ρ mode := by
      rw [B.start,B.start,p.inputs]
    have eq : (u.push ⟨floatType f,.reply f Γ.length⟩).eval (E.extend ρ Γ.length a) =
        (u.cursor ρ).push (word (floatType f) a) := by
      change (u.cursor _).push (word _ ((E.reply f Γ.length).eval _)) = _
      rw [W.stable _ _ _ h.2.1]
      simp [E.eval,E.extend,Nat.mod_eq_of_lt bound]
    rw [same,eq] at cont
    exact cont

def continueWith (p : Root) (n : Nat) (l : Log) (Γ : Facts) (s : W)
    (visit : ∀ g u, Check (p.Accept n l g u)) (e : Edge) :
    Check (p.Continue n l Γ s e) :=
  match e with
  | .next u => do
    let rest ← visit Γ u
    return ⟨by intro ρ ok mode t eq; cases eq; exact rest.down ρ ok mode⟩
  | .fork x a b => do
    let yes ← visit (.test x true::Γ) a
    let no ← visit (.test x false::Γ) b
    return ⟨by
      intro ρ ok mode t eq
      cases eq
      cases h : taken (x.eval ρ)
      · exact no.down ρ (ok.test h) mode
      · exact yes.down ρ (ok.test h) mode⟩
  | .produce u f x => do
    if h : Γ.all (Fact.fresh Γ.length) ∧ u.fresh Γ.length ∧ x.fresh Γ.length ∧ x.hi < 2^f.width then
      let rest ← visit (.produced f x Γ.length::Γ) (u.push ⟨floatType f,.reply f Γ.length⟩)
      return ⟨produced h rest.down⟩
    else none
  | .returned v => p.finish n l Γ s v
  | .trap => p.fault n l Γ s

def walk (p : Root) : (n : Nat) → (l : Log) → (Γ : Facts) → (s : W) → Check (p.Accept n l Γ s)
  | 0,_,_,_ => none
  | n+1,l,Γ,s => do
    match eq : s.frame.code with
    | [] => none
    | op::ops =>
      let t := s.code ops
      let e ← t.issueAt op
      let log := l.note op s.store
      let k ← p.continueWith n log Γ t (p.walk n log) e.val
      return ⟨by
        have same : t.code (op::t.frame.code) = s := by simp [t,W.code,← eq]
        rw [← same]
        exact issue_step e.property k.down⟩

end Root
end Oath.Wasm.LLVM
