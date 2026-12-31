import Oath.Source.Compose.Release

/- Coverage of the supported lowering rules. A derivation specifies the
   linked rows and their finite subderivations, without supplying a walk
   result or a script for the validator. A row is legal if its local rule
   holds for *any* continuation accepting those children. E.g. a return
   has no children, a fork needs both arms, and a back edge discharges
   the destination header's invariant. The depth bounds are the existing
   structural budgets; they do not bound executions of the program. -/
namespace Oath.Source.Compose
open BIR.Generic (Code Site Action Instruction fetch)
open BIR.Generic.V31 (Module decodeModule)
set_option backward.match.sparseCases false

namespace Coverage

variable {σ ρ : Type}

abbrev Rule (σ : Type) := σ → (σ → Bool) → Prop

inductive Emits (rule : Rule σ) : Nat → σ → Prop where
  | row {n s} (children : List σ)
      (lower : ∀ t ∈ children, Emits rule n t)
      (legal : ∀ pass, (∀ t ∈ children, pass t = true) → rule s pass) :
      Emits rule (n+1) s

theorem fold {rule : Rule σ} (visit : Nat → σ → Bool)
    (step : ∀ n s, rule s (visit n) → visit (n+1) s = true)
    (tree : Emits rule k start) : visit k start = true := by
  induction tree with
  | row _ _ localRule ih => exact step _ _ (localRule _ ih)

def Row (code : Code) (site : Site) (read : Action → Option ρ) (action : ρ → Action)
    (use : Instruction → ρ → Bool) :=
  ∃ i r, fetch code site = some i ∧ read i.action = some r ∧ i.action = action r ∧ use i r = true

abbrev Leaf := Scalar.Store × Scalar.Facts × Scalar.Tree

def scalar (p : Code) (l : Scalar.Layout) : Rule Leaf := fun (s,fs,t) pass =>
  Row p (Scalar.site l s) (Scalar.propose t) Scalar.Row.action fun _ =>
    Scalar.accept l (fun s fs t => pass (s,fs,t)) s fs t

theorem leaf (h : Emits (scalar p l) (min (p.length+1) 1024) (Scalar.initial f,[],f.tree)) :
    Scalar.validates p l f = true := by
  refine fold (fun n (s,fs,t) => Scalar.walk p l n s fs t) ?_ h
  rintro n ⟨s,fs,t⟩ ⟨i,r,hit,read,eq,pass⟩
  simpa only [Scalar.walk,hit,read,ite_eq_left eq.symm] using pass

abbrev Block := Nat × Control.Heads × Scalar.Store × Scalar.Facts × Control.Flow

def control (q : Control.Context) (d : Control.Definition) : Rule Block := fun (n,hs,s,fs,t) pass =>
  Row q.code (d.site s) (Control.propose t) Control.Candidate.action fun i =>
    Control.accept q d (fun n hs s fs t => pass (n,hs,s,fs,t)) n hs s fs t i.origin

def Closure (q : Control.Context) :=
  ∀ a ∈ q.db, ∃ l, q.layouts.lookup a.1 = some l ∧
    Emits (control q ⟨a.1,a.2,l⟩) (min (q.code.length+1) 2048)
      (0,[],Control.initial a.2.params,[],a.2.body)

theorem closure (h : Closure q) : Control.validates q = true := by
  apply List.all_eq_true.mpr
  rintro ⟨fn,f⟩ mem
  obtain ⟨l,found,tree⟩ := h _ mem
  refine (Option.any_eq_true ..).mpr ⟨l,found,?_⟩
  let d : Control.Definition := ⟨fn,f,l⟩
  refine fold (fun k (n,hs,s,fs,t) => Control.walk q d k n hs s fs t) ?_ tree
  rintro k ⟨n,hs,s,fs,t⟩ ⟨i,r,hit,read,eq,pass⟩
  change fetch q.code (d.site s) = some i at hit
  simpa only [Control.walk,hit,read,ite_eq_left eq] using pass

abbrev Number := Nat × Numeric.Store × Numeric.Tree

def numeric (p : Code) (l : Numeric.Layout) : Rule Number := fun (n,s,t) pass =>
  Row p (Numeric.site l s) (Numeric.propose t) Numeric.Row.action fun i =>
    Numeric.accept l (fun n s t => pass (n,s,t)) n s t i.origin

theorem number (h : Emits (numeric p l) (min (p.length+1) 2048) (0,Numeric.initial f,f.body)) :
    Numeric.validates p l f = true := by
  refine fold (fun k (n,s,t) => Numeric.walk p l k n s t) ?_ h
  rintro k ⟨n,s,t⟩ ⟨i,r,hit,read,eq,pass⟩
  simpa only [Numeric.walk,hit,read,ite_eq_left eq] using pass

abbrev Frame (H F : Type) := Nat × H × Aggregate.Store × Aggregate.Saved × F × Aggregate.Flow

def aggregate (q : Aggregate.Context) : Rule (Frame Aggregate.Heads Aggregate.Facts) :=
  fun (fn,hs,s,ss,fs,t) pass =>
    Row q.code ⟨fn,s.block,s.pc⟩ (Aggregate.propose t) Aggregate.Candidate.action fun i r =>
      decide (i.action.floating = false) && Aggregate.accept q
        (fun g h v a f u => pass (g,h,v,a,f,u)) fn hs s ss fs t i.origin r

theorem heap {id : Nat} (h : Emits (aggregate q) (min 2048 (q.code.length+1))
    (id,[],Aggregate.initial arity,[],[],t)) : Aggregate.validates q id arity t = true := by
  refine fold (fun k (g,h,v,a,f,u) => Aggregate.walk q k g h v a f u) ?_ h
  rintro k ⟨g,b,v,a,f,u⟩ ⟨i,r,hit,read,eq,pass⟩
  obtain ⟨plain,yes⟩ := Bool.and_eq_true_iff.mp pass
  simpa only [Aggregate.walk,hit,read,ite_eq_left (And.intro eq (of_decide_eq_true plain))] using yes

def indexed (q : Indexed.Layout) : Rule (Frame Indexed.Headers Bounds.Ledger) :=
  fun (fn,hs,s,ss,fs,t) pass =>
    Row q.ctx.code ⟨fn,s.block,s.pc⟩ (Aggregate.propose t) Aggregate.Candidate.action fun i r =>
      decide (i.action.floating = false) && Indexed.acceptRow q
        (fun g h v a f u => pass (g,h,v,a,f,u)) fn hs s ss fs t i.origin r

theorem mixed {id : Nat} (h : Emits (indexed q) (min 2048 (q.ctx.code.length+1))
    (id,[],Aggregate.initial arity,[],[],t)) : Indexed.validates q id arity t = true := by
  refine fold (fun k (g,h,v,a,f,u) => Indexed.walk q k g h v a f u) ?_ h
  rintro k ⟨g,b,v,a,f,u⟩ ⟨i,r,hit,read,eq,pass⟩
  obtain ⟨plain,yes⟩ := Bool.and_eq_true_iff.mp pass
  simpa only [Indexed.walk,hit,read,ite_eq_left (And.intro eq (of_decide_eq_true plain))] using yes

def Lowered (m : Module) : Plan → Prop
  | .scalar f l d =>
    Emits (scalar m.image.code l) (min (m.image.code.length+1) 1024) (Scalar.initial f,[],f.tree) ∧
    Closure (d.context m)
  | .control d => Closure (d.context m)
  | .numeric f l =>
    Emits (numeric m.image.code l) (min (m.image.code.length+1) 2048) (0,Numeric.initial f,f.body)
  | .aggregate ls arity t =>
    Emits (aggregate (ls.context m)) (min 2048 (m.image.code.length+1))
      (m.entry,[],Aggregate.initial arity,[],[],t)
  | .indexed l =>
    Emits (indexed (l.layout m)) (min 2048 (m.image.code.length+1))
      (m.entry,[],Aggregate.initial l.arity,[],[],l.body)

theorem complete (h : Lowered m plan) : validates m plan = true := by
  cases plan with
  | scalar => exact Bool.and_eq_true_iff.mpr ⟨leaf h.1,closure h.2⟩
  | control => exact closure h
  | numeric => exact number h
  | aggregate => exact heap h
  | indexed => exact mixed h

end Coverage

def Supported (s : Selection) (wire : Bytes) :=
  ∃ m plan, decodeModule wire = some m ∧ Binds s m plan ∧ Coverage.Lowered m plan

theorem coverage : Ground.Upon Supported (Ground.Accepted stage) := by
  rintro s wire ⟨m,plan,decode,⟨r,found⟩,tree⟩
  have member : r ∈ routes := by cases r <;> decide
  exact accepted.mpr ((Option.any_eq_true ..).mpr ⟨m,decode,List.any_eq_true.mpr
    ⟨r,member,(Option.any_eq_true ..).mpr ⟨plan,found,Coverage.complete tree⟩⟩⟩)

theorem release_coverage (pair : Ground.GroundGate.Pair) :
    Ground.Upon (Ground.chain Supported (fun src dst => src = pair.original ∧ dst = pair.candidate ∧
      BIR.Generic.Batch.validate pair.requests src dst = true))
      (Ground.Accepted (Ground.link stage (edit pair))) := by
  refine Ground.composeAll coverage ?_
  rintro _ _ ⟨rfl,rfl,yes⟩
  exact ⟨(),Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl⟩,yes⟩⟩

end Oath.Source.Compose
