import Oath.Source.Typing

namespace Oath.Source
set_option backward.match.sparseCases false

structure Program where
  types : Types
  bodies : List Body
  deriving DecidableEq

def Body.calls (b : Body) := b.steps.filterMap fun
  | .call sig => some sig
  | _ => none

def Program.signatures (p : Program) := p.bodies.map Body.sig

-- Check the worklist invariant independently of the elaborator. Each
-- successive body must have been requested by a preceding body. Keeping
-- the whole signature here distinguishes different instances of a helper.
def requested : List Signature → List Body → Bool
  | _,[] => true
  | seen,b::bs => decide (b.sig ∈ seen) && requested (b.calls ++ seen) bs

def validStep (ts : Types) (slots : Nat) : Step → Bool
  | .load x => x.slot < slots && x.ty < ts.length && x.live
  | .take x => x.slot < slots && x.ty < ts.length && x.live && x.owner
  | .store x => x.slot < slots && x.ty < ts.length && x.live && x.writable
  | .bind x => x.slot < slots && x.ty < ts.length
  | .cleanup scope ds => checkDrops ts scope ds &&
      scope.all (fun x => x.slot < slots && x.ty < ts.length)
  | .typed i => i < ts.length
  | .arm i k => (byIndex ts i).any fun c => k < c.plan.variants.length
  | .field i k => (byIndex ts i).any fun c => k < c.plan.fields.length ||
      c.plan.variants.any (fun a => k < a.fields.length)
  | _ => true

def Body.valid (ts : Types) (b : Body) : Bool :=
  b.sig.result < ts.length && b.sig.arguments.all (· < ts.length) &&
  b.sig.inputs.all (·.ty < ts.length) && b.steps.all (validStep ts b.slots)

-- Only constants may occur in constant initializers. Cycles, including
-- self-use, cannot enter the successive layers of closed definitions.
def constantsClosed (bs : List Body) : Bool := Id.run do
  let cs := bs.filter (·.sig.constant)
  let mut done := []
  for _ in cs do
    done := (cs.filter fun b => b.calls.all fun c => decide (c ∈ done)).map Body.sig
  return done.length == cs.length

def Program.valid (t : Target) (entry : Symbol) (p : Program) : Bool :=
  validTypes t p.types && p.bodies.all (Body.valid p.types) && constantsClosed p.bodies &&
  decide p.signatures.Nodup &&
  (p.bodies.all fun b => b.calls.all fun c => decide (c ∈ p.signatures)) &&
  match p.bodies with
  | [] => false
  | b::bs => decide (b.sig.symbol = entry) && !b.sig.constant && b.sig.arguments.isEmpty &&
      requested b.calls bs

private def drain : Nat → Nat → List Body → Check (List Body)
  | 0,_,_ => failure
  | n+1,i,acc => do
    let some j := byIndex (← get).jobs i | return acc.reverse
    let body ← elaborate j
    drain n (i+1) (body::acc)

def work (entry : Symbol) : Check Program := do
  let j ← specialize (← ask (.root entry)) []
  guard (!j.sig.constant)
  schedule j
  let bs ← drain 2049 0 []
  let c ← get
  return ⟨c.types,bs⟩

def demand (t : Target) (entry : Symbol) : Demand (Option Program) :=
  ((work entry {target := t}).run).thenDo fun out => .done (out.map Prod.fst)

structure Resolution where
  program : Program
  reads : Reads

def resolveCatalog (t : Target) (entry : Symbol) (c : Catalog) : Option Resolution := do
  let (some p,rs) ← (demand t entry).run c.resolve 65536 | none
  if p.valid t entry then return ⟨p,rs⟩ else none

-- For a standalone module selection the package id is the empty byte
-- string. Workspace manifests and sources are consumer inputs. The
-- verifier never asks an untrusted sidecar which declarations to load.
structure Selection where
  target : Target
  entry : Symbol
  descriptors : Files
  sources : Files
  deriving DecidableEq

def Selection.index (s : Selection) : Option Catalog := do
  let graph ← if s.descriptors.isEmpty then do
      guard s.entry.package.isEmpty
      pure [Package.mk [] [] []]
    else packages s.descriptors s.entry.package
  catalog graph s.sources

def resolve (s : Selection) : Option Resolution :=
  s.index.bind (resolveCatalog s.target s.entry)

def fromKey (k : Ground.GroundGate.Key) (entry : Symbol) (descriptors : Files) :
    Option Selection := do
  guard (Ground.GroundGate.supported k.profile && decide (k.sources = canonical k.sources))
  let t := if k.profile = Ground.GroundGate.wasm then Target.wasm32 else .linux64
  return ⟨t,entry,descriptors,k.sources⟩

structure Candidate where
  subject : Selection
  program : Program

def confirms (s : Selection) (candidate : Candidate) : Bool :=
  decide (s = candidate.subject) && (resolve s).any fun r => decide (r.program = candidate.program)

end Oath.Source
