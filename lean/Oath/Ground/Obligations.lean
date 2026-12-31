import Oath.Ground.Gate
import Oath.Ground.Composition

/- Obligations on implementations. Neither possession of a completion
   nor the existence of an LLVM output discharges a semantic premise. -/
namespace Oath.Ground.GroundGate

variable {S Reading Lowering Hint I O V : Type}

-- Coverage is conditional on a successful stock frontend when there is
-- no independent producer. The source fragment and legal lowering are
-- specified independently of the reader and witness checker.
structure Frontend (S Reading Lowering : Type) where
  fragment : S → Profile → Prop
  stockValid : S → Profile → Prop
  read : S → Option Reading
  lower : Reading → Profile → Option (Key × Lowering)
  legal : S → Reading → Key → Prop
  check : Reading → Key → Lowering → Bool
  wellFormed : Key → Prop

def FrontendCoverage (f : Frontend S Reading Lowering) : Prop :=
  ∀ s p, supported p = true → f.fragment s p → f.stockValid s p →
    ∃ a k w, f.read s = some a ∧ f.lower a p = some (k,w) ∧ k.profile = p ∧
      f.legal s a k ∧ f.check a k w = true ∧ f.wellFormed k

-- Each installation includes the ABI, loader, permissions, service and
-- resource assumptions. Observations include visible failures and
-- divergence. Prefix safety and progress are separate from refinement.
structure Backend (Hint I O : Type) where
  hash : Digest
  authorized : Key → Prop
  fragment : Key → Prop
  install : Key → Bytes → Prop
  source : Key → Spec I O
  target : Key → Bytes → Bytes → Spec I O
  prefixesSafe : Key → Bytes → Bytes → I → Prop
  progresses : Key → Bytes → Bytes → I → Prop
  preservesEdits : Key → Bytes → Prop
  validate : Key → Route → Bytes → Hint → Bool
  emit : Key → Bytes × Hint

variable {b : Backend Hint I O} {k : Key} {r : Route} {base out : Bytes}
  {c : Completion} {hint : Hint}

def Corresponds (b : Backend Hint I O) (k : Key) (out : Bytes) : Prop :=
  b.preservesEdits k out ∧ ∀ env, b.install k env →
    Refines (b.source k) (b.target k out env) ∧
    ∀ i, (b.source k).dom i → b.prefixesSafe k out env i ∧ b.progresses k out env i

def accept (b : Backend Hint I O) (k : Key) (r : Route) (base out : Bytes)
    (c : Completion) (h : Hint) : Bool :=
  join b.hash k r base out c && b.validate k r out h

def Soundness (b : Backend Hint I O) : Prop :=
  ∀ k, b.authorized k → ∀ r base out c h, accept b k r base out c h = true →
    c = complete b.hash k r base out ∧ Corresponds b k out

theorem sound (check : ∀ k, b.authorized k → ready k = true →
    ∀ r out h, b.validate k r out h = true → Corresponds b k out) : Soundness b := by
  intro k auth r base out c h ok
  obtain ⟨eq,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rd,same⟩ := joined.mp eq
  exact ⟨same,check k auth rd r out h valid⟩

-- A total function constructs both bytes and evidence. Coverage is for
-- its specific result on every admitted middle image, independently of
-- any successful fast path, search budget or supplied hint.
def StructuralCoverage (b : Backend Hint I O) (wellFormed : Key → Prop) : Prop :=
  ∀ k, b.fragment k → wellFormed k → b.authorized k →
    ready k = true ∧ b.validate k .structural (b.emit k).1 (b.emit k).2 = true ∧
      Corresponds b k (b.emit k).1

theorem structural {wf : Key → Prop} (coverage : StructuralCoverage b wf)
    (fragment : b.fragment k) (valid : wf k) (auth : b.authorized k) (base : Bytes) :
    ∃ out h c, b.emit k = (out,h) ∧ accept b k .structural base out c h = true ∧
      Corresponds b k out := by
  obtain ⟨rd,ok,corr⟩ := coverage k fragment valid auth
  exact ⟨_,_,complete b.hash k .structural base (b.emit k).1,rfl,
    Bool.and_eq_true_iff.mpr ⟨joined.mpr ⟨rd,rfl⟩,ok⟩,corr⟩

theorem frontend {f : Frontend S Reading Lowering}
    (front : FrontendCoverage f) (back : StructuralCoverage b f.wellFormed)
    (admit : ∀ s a k, f.legal s a k → f.wellFormed k → b.fragment k ∧ b.authorized k)
    {s p} (profile : supported p = true) (fragment : f.fragment s p)
    (stock : f.stockValid s p) (base : Bytes) :
    ∃ a k w out h c, f.read s = some a ∧ f.lower a p = some (k,w) ∧ k.profile = p ∧
      f.check a k w = true ∧ b.emit k = (out,h) ∧
      accept b k .structural base out c h = true ∧ Corresponds b k out := by
  obtain ⟨a,k,w,read,lower,eq,legal,ok,wf⟩ := front s p profile fragment stock
  obtain ⟨frag,auth⟩ := admit s a k legal wf
  obtain ⟨out,h,c,emit,valid,corr⟩ := structural back frag wf auth base
  exact ⟨a,k,w,out,h,c,read,lower,eq,ok,emit,valid,corr⟩

-- The final read is under the publication lock. An operational failure
-- (including a failed atomic rename) leaves the source verdict intact.
structure Stage where
  baseline : Bytes
  bytes : Bytes
  installation : Bytes
  operational : Bool

def deliver (b : Backend Hint I O) (k : Key) (r : Route) (c : Completion) (h : Hint)
    (s : Stage) (verdict : V) : V × Option Bytes :=
  (verdict, if s.operational && decide (s.installation = k.installation) &&
    accept b k r s.baseline s.bytes c h then some s.bytes else none)

def Delivery (b : Backend Hint I O) : Prop :=
  ∀ k r c h s (verdict : V),
    (deliver b k r c h s verdict).1 = verdict ∧
    ∀ bytes, (deliver b k r c h s verdict).2 = some bytes ↔
      s.operational = true ∧ s.installation = k.installation ∧
      accept b k r s.baseline s.bytes c h = true ∧ bytes = s.bytes

theorem delivery : Delivery (V := V) b := by
  intro k r c h s verdict
  refine ⟨rfl,?_⟩
  intro bytes
  simp only [deliver, Bool.and_eq_true_iff, decide_eq_true_eq]
  split
  · rename_i ok
    exact ⟨fun e => ⟨ok.1.1,ok.1.2,ok.2,(Option.some.inj e).symm⟩,fun h => congrArg some h.2.2.2.symm⟩
  · rename_i no
    exact ⟨(fun e => nomatch e),fun h => (no ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩).elim⟩

theorem published (soundness : Soundness b) (auth : b.authorized k) {s : Stage} {v : V}
    (ok : (deliver b k r c hint s v).2 = some out) :
    s.installation = k.installation ∧ c.artifact.bytes = out ∧ Corresponds b k out := by
  obtain ⟨_,install,valid,rfl⟩ := (delivery k r c hint s v).2 _ |>.mp ok
  obtain ⟨rfl,corr⟩ := soundness k auth _ _ _ _ _ valid
  exact ⟨install,rfl,corr⟩

end Oath.Ground.GroundGate
