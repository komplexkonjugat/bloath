import Oath.X64.SharedEntry
import Oath.X64.SharedRows

/- The installation is an invocation input, never a premise of assembly.
   The checker uses the body's link coordinates for both RIP-relative
   transfers and the imported allocator. External effects retain the
   provider contract. A floating reply schedule witnesses just one path. -/
namespace Oath.X64.Structural.DSO
open Oath.BIR.Generic (Config Wide Policy Visits)
open Oath.BIR.Opt.Release (Arg)
open Oath.Ground (Path)
set_option backward.match.sparseCases false

structure Call where
  thread : Thread
  caller : Machine
  args : List Arg
  floor : Nat
  allocator : Heap.Policy
  bound : Nat
  fuel : Nat
  tape : List Numeric.Picker := []

def Call.storage (a : Call) (start : Machine) : Storage.Host := ⟨a.thread.slots,start,a.args⟩
def Call.heap (a : Call) (start : Machine) : Heap.Host :=
  ⟨a.storage start,imports,a.floor,a.allocator⟩
def Call.numeric (a : Call) (start : Machine) : Host :=
  ⟨a.thread.slots,start,a.args.flatMap Storage.raw⟩

def Plan.inputs (p : Plan) (a : Call) := match p with
  | .numeric q => (q.signatures.lookup q.program.entry).any fun (sig : Numeric.Signature) =>
    a.args.all (· matches .word _) && Numeric.inputs a.caller sig.params (a.args.flatMap Storage.raw)
  | _ => Storage.inputs a.caller 0 p.entry.params a.args && Storage.immutable a.caller.core.mem a.args

def Plan.floating : Plan → Option BIR.Generic.FP
  | .numeric p => (p.signatures.lookup p.program.entry).bind (·.result)
  | _ => none

def runBody (p : Plan) (t : Numeric.Binary) (a : Call) (start : Machine) : Option Result :=
  match p with
  | .storage q => Storage.verify bodyPC q t.toText (a.storage start) a.bound a.fuel
  | .heap q => Heap.verify bodyPC q t.toText (a.heap start) a.bound a.fuel
  | .numeric q =>
    (Numeric.verify bodyPC q t (a.numeric start) a.bound a.fuel a.tape).map (·.result)

-- A common observation with fragment-specific target transitions.
-- Keep the actual target paths, including every prologue and cleanup.
def Ran (p : Plan) (t : Numeric.Binary) (a : Call) (start : Machine) (r : Result) : Prop :=
  match p with
  | .storage q => ∃ e, Storage.prepare bodyPC q t.toText (a.storage start) = some e ∧
      Storage.Verified ⟨q,e,a.args⟩ a.bound (Storage.start q (a.storage start) a.bound) r ∧
      Storage.immutable r.out.core.mem a.args = true
  | .heap q => ∃ ctx, Heap.prepare bodyPC q t.toText (a.heap start) = some ctx ∧
      Storage.immutable r.out.core.mem a.args = true ∧
      Heap.readOnly r.out.core.mem poolPC q.pool.bytes = true ∧
      ∀ provider, Heap.Contract ctx.rt provider →
        Heap.Verified ctx provider a.bound (Heap.start q (a.heap start) a.bound) r
  | .numeric q => ∃ ctx, Numeric.prepare bodyPC q t (a.numeric start) = some ctx ∧
      Numeric.Replay ctx a.bound (Numeric.start q (a.numeric start) a.bound) r

variable {p : Plan} {t : Numeric.Binary} {a : Call} {start : Machine} {r : Result}

theorem ran (ok : runBody p t a start = some r) : Ran p t a start r := by
  cases p with
  | storage q =>
    obtain ⟨e,prep,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,check,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard] at h
    split at h
    · next views =>
      cases h
      exact ⟨e,prep,Storage.checked (c := Storage.start q (a.storage start) a.bound)
        (Nat.le_refl _) check,views⟩
    · contradiction
  | heap q =>
    obtain ⟨ctx,prep,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,check,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard] at h
    split at h
    · next valid =>
      cases h
      obtain ⟨views,pool⟩ := Bool.and_eq_true_iff.mp valid
      exact ⟨ctx,prep,views,pool,fun _ runtime =>
        Heap.checked (c := Heap.start q (a.heap start) a.bound) runtime (Nat.le_refl _) check⟩
    · contradiction
  | numeric =>
    obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_,prep,check⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_,prep,Numeric.checked check⟩

-- For numeric rows take every Wide write. A release certificate can
-- narrow this only with a proof covering the writes of the invocation.
def Plan.allow : Plan → Policy
  | .numeric _ => fun _ _ _ _ => True
  | _ => Policy.fixed

def SourceRun (p : Plan) (a : Call) (i : Config) :=
  Visits (Policy.moves (some p.allow) p.program.code) (p.entry.start a.args .frozen) i

private theorem packets (path : Path (Source p.program) (p.entry.start a.args .frozen) n i) :
    SourceRun p a i := by
  induction path with
  | nil => exact .start
  | more _ step ih => exact .step ih (Policy.packet _ step)

private theorem writes {q : Numeric.Plan}
    (path : Path (Wide q.program.code) (q.exportFn.start a.args .frozen) n i) :
    SourceRun (.numeric q) a i := by
  induction path with
  | nil => exact .start
  | more _ step ih =>
    refine .step ih ?_
    rcases BIR.Generic.wide_iff.mp step with packet|⟨op,v,u,offered⟩
    · exact .inl packet
    · exact .inr ⟨op,v,u,offered,trivial⟩

private theorem words (xs : List Arg) (ok : xs.all (· matches .word _) = true) :
    (xs.flatMap Storage.raw).map Arg.word = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨word,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases x with
    | view => contradiction
    | word => exact congrArg (List.cons _) (ih tail)

structure Observation (p : Plan) (t : Numeric.Binary) (a : Call) (start : Machine) (r : Result) : Prop where
  mapped : start.core.mem.Executable bodyPC t.listing.bytes
  observed : ∃ e i, e.program = p.program ∧ e.code = t.toText ∧ e.start = start ∧
    e.tls = a.thread.slots ∧ SourceRun p a i ∧ Exit e i r
  vector : ∀ f, p.floating = some f →
    SysV.Result.xmm0.read r.out f.width = r.out.core.regs.read GP.rax

private theorem scalar {e : Image} {i : Config} (setup : Storage.prepare bodyPC p.base t.toText
    (a.storage start) = some e) (int : p.floating = none)
    (src : Path (Source e.program) (p.entry.start a.args .frozen) n i) (exit : Exit e i r) :
    Observation p t a start r := by
  obtain ⟨prog,text,init,tls,_,_,mapped,_⟩ := Storage.prepared setup
  rw [prog] at src
  exact ⟨mapped,⟨e,i,prog,text,init,tls,packets src,exit⟩,fun _ bad => by rw [int] at bad; contradiction⟩

private theorem vector {q : Numeric.Plan} {ctx : Numeric.Context} {i : Config}
    (input : (Plan.numeric q).inputs a = true)
    (prep : Numeric.prepare bodyPC q t (a.numeric start) = some ctx)
    (src : Path (Wide ctx.plan.program.code)
      (q.exportFn.start ((a.args.flatMap Storage.raw).map Arg.word) .frozen) n i)
    (exit : Numeric.Exit ctx i r) : Observation (.numeric q) t a start r := by
  have c := Numeric.prepared prep
  obtain ⟨_,_,both⟩ := (Option.any_eq_true ..).mp input
  have eq := words _ (Bool.and_eq_true_iff.mp both).1
  rw [c.plan,eq] at src
  refine ⟨c.code,⟨_,_,c.program,c.text,c.start,c.tls,writes src,exit.toExit⟩,?_⟩
  intro f sig
  apply exit.float
  simpa only [Plan.floating,c.signature,Option.bind_some] using sig

theorem body (input : p.inputs a = true) (proof : Ran p t a start r) : Observation p t a start r := by
  cases p with
  | storage q =>
    obtain ⟨e,prep,verified,_⟩ := proof
    obtain ⟨_,_,i,_,src,exit⟩ := verified.paths
    exact scalar prep rfl src exit
  | heap q =>
    obtain ⟨ctx,prep,_,_,all⟩ := proof
    obtain ⟨_,_,i,_,src,exit⟩ := (all _ (Heap.reference_contract _)).paths
    exact scalar (Heap.prepared prep).1 rfl src exit
  | numeric q =>
    obtain ⟨ctx,prep,replay⟩ := proof
    obtain ⟨_,_,cursor,_,_,src,exit⟩ := replay.path
    exact vector input prep src exit

-- A separate formulation for arbitrary finite paths under the existing
-- prefix invariants. No invocation fuel or replay success is assumed.
def Returns (p : Plan) (t : Numeric.Binary) (a : Call) (start out : Machine) : Prop :=
  match p with
  | .storage q => ∃ e n, Storage.prepare bodyPC q t.toText (a.storage start) = some e ∧
      Storage.Safe ⟨q,e,a.args⟩ a.bound (Storage.start q (a.storage start) a.bound) ∧
      Path e.Step start n out ∧ out.core.pc = e.stop
  | .heap q => ∃ ctx provider n y, Heap.prepare bodyPC q t.toText (a.heap start) = some ctx ∧
      Heap.Contract ctx.rt provider ∧ Heap.Safe ctx a.bound (Heap.start q (a.heap start) a.bound) ∧
      Path (ctx.Step provider) (Heap.clean start) n y ∧ y.machine = out ∧ out.core.pc = ctx.image.stop
  | .numeric q => ∃ ctx n, Numeric.prepare bodyPC q t (a.numeric start) = some ctx ∧
      Numeric.Safe ctx a.bound (Numeric.start q (a.numeric start) a.bound) ∧
      Path (Numeric.Run ctx) start n out ∧ out.core.pc = ctx.image.stop

theorem reflect (input : p.inputs a = true) (h : Returns p t a start out) :
    ∃ r, r.out = out ∧ Observation p t a start r := by
  cases p with
  | storage q =>
    obtain ⟨e,_,prep,safe,path,stop⟩ := h
    have rel : Storage.Related ⟨q,e,a.args⟩ a.bound start (q.exportFn.start a.args .frozen) :=
      ⟨_,safe,rfl,rfl⟩
    obtain ⟨_,_,r,src,exit,eq⟩ := Storage.reflect rel path stop
    exact ⟨r,eq,scalar prep rfl src exit⟩
  | heap q =>
    obtain ⟨ctx,_,_,_,prep,contract,safe,path,rfl,stop⟩ := h
    have rel : Heap.Related ctx a.bound (Heap.clean start) (q.exportFn.start a.args .frozen) :=
      ⟨_,safe,rfl,rfl⟩
    obtain ⟨_,_,_,_,r,src,exit,eq⟩ := Heap.reflect contract rel path stop
    exact ⟨r,eq,scalar (Heap.prepared prep).1 rfl src exit⟩
  | numeric =>
    obtain ⟨_,_,prep,safe,path,stop⟩ := h
    obtain ⟨_,_,r,src,eq,exit⟩ := Numeric.reflect safe path stop
    exact ⟨r,eq,vector input prep src exit⟩

end Oath.X64.Structural.DSO
