import Oath.Wasm.LLVM.Optimized.Choices

/- The vector path has no back edges, memory operations or scalar tail.
   The arithmetic groups are consumed in instruction order on the original
   link. A declined shape cannot fall through to a canonical SIMD run. -/
namespace Oath.Wasm.LLVM.Optimized
open GroundProgress (Cover)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def Accept (p : Root) (n : Nat) (l : Log) (g : Groups) (u : W) :=
  p.Accept n l g.flatten u

def Continue (p : Root) (n : Nat) (l : Log) (g : Groups) (u : W) (r : Calc) :=
  ∀ ρ, Holds g ρ → ∀ mode v, (r.plan u ρ).Next v →
    Cover p.spec (p.src.start ρ mode) ⟨n,l,v⟩

theorem unchanged (p : Root) {ρ σ : Env} (eq : σ.arg = ρ.arg)
    (a : ABI) (start : p.src = a.src) (mode : BIR.Mode) :
    p.src.start σ mode = p.src.start ρ mode := by
  rw [start,a.start,a.start,actual_eq a.inputs σ ρ 0 (fun j _ => congrFun eq j)]

def continueVector (p : Root) (a : ABI) (start : p.src = a.src) (n : Nat) (l : Log)
    (g : Groups) (visit : ∀ b u, Check (Accept p n l b u)) (u : W) (r : Calc) :
    Check (Continue p n l g u r) :=
  match r with
  | .exact v => do
    let tail ← visit g (u.push v)
    return ⟨by intro ρ ok mode t next; cases next; exact tail.down ρ ok mode⟩
  | .double d => do
    let i := g.flatten.length
    if h : d.space u g.flatten i then
      let tail ← visit (d.facts i::g) (u.push ⟨.v128,(D.answers i).raw⟩)
      return ⟨by
        intro ρ ok mode t next
        cases next with
        | produced choice =>
          obtain ⟨σ,args,valid,resume⟩ := D.extend h ok choice
          have rest := tail.down σ valid mode
          rw [unchanged p args a start mode,resume] at rest
          exact rest⟩
    else none
  | .produce q => do
    let i := g.flatten.length
    if h : q.space u g.flatten i then
      let tail ← visit (q.facts i::g) (u.push ⟨.v128,(Q.answers i).raw⟩)
      return ⟨by
        intro ρ ok mode t next
        cases next with
        | produced choice =>
          obtain ⟨σ,args,valid,resume⟩ := Q.extend h ok choice
          have rest := tail.down σ valid mode
          rw [unchanged p args a start mode,resume] at rest
          exact rest⟩
    else none

theorem reversed (h : Holds g ρ) : Holds g.reverse ρ := by
  intro r mem
  obtain ⟨f,inList,inside⟩ := List.mem_flatten.mp mem
  exact h r (List.mem_flatten.mpr ⟨f,List.mem_reverse.mp inList,inside⟩)

def finish (p : Root) (a : ABI) (start : p.src = a.src)
    (n : Nat) (l : Log) (g : Groups) (s : W) (v : V) :
    Check (p.Continue n l g.flatten s (.returned v)) := do
  let r ← File.replay p.spec.code (p.spec.code.length+1) (File.ofB a.src) g.reverse
  if h : r.val = v.e ∧ v.ty = p.spec.result ∧ v.e.hi < 2^v.ty.width ∧
      s.store.poisoned = false ∧ l.wrote = false then
    return ⟨by
      intro ρ ok mode u next
      cases next
      obtain ⟨t,id,j,path⟩ := r.property ρ (reversed ok) mode
      rw [File.beginCall,h.1,← start] at path
      have owner : t.id = p.spec.id := id.trans ((congrArg B.id start.symm).trans p.owner)
      refine .stop rfl ⟨j,_,path,t.eval ρ,_,rfl,owner,
        .inl ⟨v.e.eval ρ,rfl,?_,?_,h.2.2.2⟩⟩
      · rw [← h.2.1]; exact E.small ρ h.2.2.1
      · rw [← h.2.1]; rfl⟩
  else none

def plain (p : Root) (a : ABI) (start : p.src = a.src) (n : Nat) (l : Log)
    (g : Groups) (visit : ∀ b u, Check (Accept p n l b u)) (s : W) (e : Edge) :
    Check (p.Continue n l g.flatten s e) :=
  match e with
  | .next u => do
    let tail ← visit g u
    return ⟨by intro ρ ok mode t next; cases next; exact tail.down ρ ok mode⟩
  | .produce u f x => do
    let i := g.flatten.length
    if h : g.flatten.all (Fact.fresh i) ∧ u.fresh i ∧ x.fresh i ∧ x.hi < 2^f.width then
      let tail ← visit ([.produced f x i]::g) (u.push ⟨floatType f,.reply f i⟩)
      return ⟨Root.produced h tail.down⟩
    else none
  | .returned v => finish p a start n l g s v
  | _ => none

def linear : Instr → Bool
  | .localGet _ | .localSet _ | .localTee _ | .finish | .numeric _
  | .int32 _ | .int64 _ | .float32 _ | .float64 _ => true
  | _ => false

def inspect (p : Root) (a : ABI) (start : p.src = a.src)
    (n : Nat) (l : Log) (g : Groups) (s : W) (op : Instr)
    (visit : ∀ b u, Check (Accept p n (l.note op s.store) b u)) :
    Check (Accept p (n+1) l g (s.code (op::s.frame.code))) :=
  match op with
  | .simd k arg => do
    let r ← issueVector s k arg
    let tail ← continueVector p a start n _ g visit r.val.1 r.val.2
    return ⟨by
      intro ρ ok mode
      apply Cover.step (Nat.succ_pos n) rfl
      · exact ⟨_,_,r.property ρ,Plan.canonical_next (issued (r.property ρ)).2.2⟩
      · rintro u ⟨q,eq,next⟩
        cases Option.some.inj (eq.symm.trans (r.property ρ))
        exact tail.down ρ ok mode u next⟩
  | op => do
    guard (linear op)
    let e ← s.issueAt op
    let tail ← plain p a start n _ g visit s e.val
    return ⟨Root.issue_step e.property tail.down⟩

def walk (p : Root) (a : ABI) (start : p.src = a.src) :
    (n : Nat) → (l : Log) → (g : Groups) → (s : W) → Check (Accept p n l g s)
  | 0,_,_,_ => none
  | n+1,l,g,s => do
    match eq : s.frame.code with
    | [] => none
    | op::ops =>
      let t := s.code ops
      let result ← inspect p a start n l g t op (walk p a start n (l.note op s.store))
      return ⟨by
        have same : t.code (op::t.frame.code) = s := by simp [t,W.code,← eq]
        rw [← same]
        exact result.down⟩

def registersOnly (t : Target) (wasm : Bytes) (a : ABI) (m : BIR.Generic.V31.Module) :
    Check (Corresponds wasm a (specOf t a m)) := do
  let w ← a.launch wasm t
  let root := a.root m.image.code t.physical t.base
  let ok ← walk root a rfl w.val.frame.code.length {} [] w.val
  return ⟨by
    intro args valid mode
    obtain ⟨ρ,rfl⟩ := represent (xs := a.inputs) valid 0
    rw [registers_actual,← a.start]
    exact ⟨_,_,w.property ρ,rfl,ok.down ρ (by intro _ h; contradiction) mode⟩⟩

end Oath.Wasm.LLVM.Optimized
