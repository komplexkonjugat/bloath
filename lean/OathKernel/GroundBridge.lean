import OathKernel.BIR.Authorization
import Oath.X64.Replay.Validate
import Oath.Wasm.Replay.Validate

/- Replace just the source authorization at publication. The consumer
   fixes both the proof graph review and the entire target pin. No conversion to
   legacy graph evidence is used. Retain the frontend, relocation, ABI,
   independent binary validation, routing and installation checks. -/
namespace OathKernel.GroundBridge
open Oath.BIR.Generic Oath.BIR.Opt Oath.Ground BIR
set_option backward.match.sparseCases false
set_option maxHeartbeats 2400000

variable {a : Packet} {t : Receipt} {v : GroundGate.Pair} {name ws : List Nat}

def original (a : Packet) (t : Receipt) := (implementation a.review t.plan).image

-- A pinned reference includes its own entry, domain, witness and proof graph
-- statements. Checking the hash does not replace checking those fields.
abbrev Hash := Oath.BIR.Reference.Request → List Nat → String

def locked (a : Packet) (hash : Hash) (snapshot statements reference entry : List Nat)
    (digest : String) (input result : Oath.BIR.Ty) (interval : Range) (witness : Nat) :=
  let k := a.review.key
  decide (a.review.role.paired = true ∧ snapshot ≠ [] ∧ digest ≠ "" ∧
    digest = hash a.review.request reference ∧ statements = raw a.capture.pin ∧
    reference = raw k.original.bytes ∧ entry = raw k.original.name ∧
    input = k.input.ty ∧ result = k.result.ty ∧ interval = k.domain ∧ witness = k.witness)

theorem Authority.start (h : Authority a name ws v t) (x : Nat) (mode : Oath.BIR.Mode) :
    BIR.start (implementation a.review t.plan).layout x mode =
      (.run (realize (original a t).entry x (first 0 ⟨x,x⟩)),⟨.empty,[],mode⟩) := by
  rw [first_exact h.selected.params (show Covers ⟨x,x⟩ x from ⟨.refl,.refl⟩),
    h.slot,h.selected.id]
  rfl

namespace X64
open Oath.X64 Oath.X64.Replay
variable {p q : Pin} {digest : Digest} {s : SourceStage} {hash : Hash}

theorem runs (h : Authority a name ws v t) (x : Words) :
    ∃ n, Runs t.plan.reference (x 0 % a.review.key.input.bound) n ∧
      Execution (original a t).image.code (Replay.start (original a t).entry ws x)
        (.returned (.word n)) := by
  let z := x 0 % a.review.key.input.bound
  obtain ⟨n,_,ref,run⟩ := h.runs z (Nat.mod_lt _ (Nat.two_pow_pos _))
  have eq : BIR.start (implementation a.review t.plan).layout z .frozen =
      Replay.start (original a t).entry ws x := by
    rw [h.start,h.widths]
    unfold Replay.start realize
    congr 4
    funext l
    cases l with
    | reg => rfl
    | slot i =>
      cases i with
      | zero => simp only [BIR.first,ite_true]; rfl
      | succ => rfl
  exact ⟨n,ref,eq ▸ run .frozen⟩

def reference (a : Packet) (t : Receipt) : Replay.Model :=
  ⟨fun x j => ∃ n st w, Runs t.plan.reference (x 0 % a.review.key.input.bound) n ∧
      j = (.stop st (.returned (.word n)),w),fun _ => True⟩

theorem terminates (plain : integer code) (run : Execution code i e) :
    Eventually (must (Wide code)) Stopped i := by
  induction run with
  | done => exact .done _ ⟨_,_,_,rfl⟩
  | tick step _ ih =>
    rename_i s w c m e _
    refine .step _ (Wide code _) ⟨⟨(c,{w with memory := m}),.canonical ?_⟩,fun _ h => h⟩ ?_
    · unfold Oath.BIR.Generic.Step
      rw [step]
      exact ⟨(),rfl⟩
    intro j move
    have eq := ordinary plain move
    unfold Oath.BIR.Generic.Step at eq
    rw [step] at eq
    obtain ⟨_,rfl⟩ := eq
    exact ih

theorem reflects (h : Authority a name ws v t) :
    Simulation (original a t) ws (reference a t) := by
  constructor
  · rintro x _ _ path ⟨st,e,w,rfl⟩
    obtain ⟨n,ref,exec⟩ := runs h x
    exact ⟨n,st,w,ref,by rw [exec.unique (reached h.plain (visited path))]⟩
  intro x _
  obtain ⟨_,_,exec⟩ := runs h x
  exact terminates h.plain exec

def release (l : Links) (symbol : List Nat) :=
  let v := l.verified
  let r := l.release
  (V31.decodeModule r.original).any fun b =>
    (Release.inventory b [(b.entry,symbol)]).any fun roster =>
      decide (r.requests = v.requests.map (Release.relocate b.image)) &&
      Release.verify roster Release.Platform.linux.name .linux v.requests
        v.original v.candidate r.original r.candidate

-- The original replay's no-plan branch permits only the identity batch.
-- Here the full word domain supplies Batch.Covers directly, even for
-- nonempty edits. Recheck the same physical union in the release image.
theorem square {l : Links} (h : Authority a name ws l.verified t)
    (ok : release l symbol) : ∃ d, Square l ws (original a t) d := by
  have auth : Batch.Covers (original a t).image.code l.verified.requests
      (roots (original a t).entry ws) := by
    apply covers h.read h.plain h.valid
    rintro _ ⟨x,rfl⟩
    obtain ⟨_,_,run⟩ := runs h x
    exact ⟨_,run⟩
  obtain ⟨_,wire,inv⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨r,_,link⟩ := (Option.any_eq_true ..).mp inv
  obtain ⟨shift,check⟩ := Bool.and_eq_true_iff.mp link
  obtain ⟨_,b,bound⟩ := Release.verified check
  cases Option.some.inj (h.read.symm.trans bound.source)
  cases Option.some.inj (bound.release.symm.trans wire)
  have same := of_decide_eq_true shift
  have host := preserved h.read h.valid auth
  have target : GroundGate.Preserved l.release (roots (original a t).entry ws) := by
    apply preserved bound.release
    · rw [same]; exact bound.relocated
    · rw [same]; exact relocate bound.linked.relative auth
  obtain ⟨_,d,hc,hd,after⟩ := bound.candidates
  refine ⟨d,h.read,hd,⟨r,_,bound,same⟩,host,target,?_⟩
  obtain ⟨_,_,old,new,_,_,paths⟩ := host
  rw [V31.decode,h.read,Option.map_some] at old
  rw [V31.decode,hc,Option.map_some] at new
  cases old; cases new
  intro x
  exact Release.compose (paths _ ⟨x,rfl⟩).2 (Release.relative_wide after.relative)

def policy (a : Packet) (p : Pin) (hash : Hash) :=
  match p.lock with
  | none => decide (a.review.role = Role.base)
  | some l => locked a hash l.snapshot l.statements l.reference l.referenceName
      l.hash l.input l.result l.interval l.witness

def gate (a : Packet) (s : SourceStage) (p : Pin) (hash : Hash) :=
  authorizePDO a p.name p.widths p.links.verified &&
  policy a p hash && decide (p.source.target = .linux64 ∧ p.toolchain = compiler) &&
  s.check p.source p.links.verified.original p.widths && release p.links (octets p.symbol)

def check (a : Packet) (s : SourceStage) (p q : Pin) (hash : Hash) (digest : Digest) :=
  gate a s p hash && decide (q = p ∧ (p.route = .structural ∨ p.declined = none)) &&
    p.interface && LLVM.Fallback.publish (consumer p digest (gate a s p hash))
      p.key p.offer p.sent (p.stage digest)

theorem residual (ok : a.check = some t) (used : l ∈ t.evidence.residual) :
    check a s p q hash digest = false := by
  rw [check,gate,refuse_pdo ok used]
  rfl

structure Grounded (a : Packet) (s : SourceStage) (p : Pin) (hash : Hash) (digest : Digest)
    (t : Receipt) (d : V31.Module) (model : Replay.Model) : Prop where
  authority : Authority a p.name p.widths p.links.verified t
  lock : policy a p hash
  profile : p.source.target = .linux64 ∧ p.toolchain = compiler
  source : s.denotes p.source (original a t) model
  simulation : Simulation (original a t) p.widths model
  edits : Square p.links p.widths (original a t) d
  delivery : Delivered p digest true
  binary : Refinement p (original a t) d model
  checkedBinary : Refinement p (original a t) d (reference a t)

theorem sound (ok : check a s p q hash digest) :
    q = p ∧ ∃ t d model, Grounded a s p hash digest t d model := by
  obtain ⟨tests,pub⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨tests,abi⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨pass,same⟩ := Bool.and_eq_true_iff.mp tests
  rw [pass] at pub
  obtain ⟨_,_,_,selected,valid,install,_⟩ := LLVM.Fallback.published pub
  have done : Delivered p digest true :=
    ⟨(Bool.and_eq_true_iff.mp pub).2,selected,valid,(of_decide_eq_true install).1,install⟩
  obtain ⟨tests,rel⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨tests,src⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨tests,profile⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨pdo,lock⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨t,h⟩ := authorize_sound pdo
  obtain ⟨d,sq⟩ := square h rel
  obtain ⟨model,denotes,sim⟩ := s.sound src h.read
  obtain ⟨sub,hit,bound,_,route⟩ := done.validated
  have file : sub.bir = p.links.release.candidate :=
    congrArg (fun l : GroundGate.Leaf => l.release.candidate) (List.cons.inj bound.leaves).1.symm
  have nameEq : sub.name = p.symbol := (List.cons.inj bound.exports).1.symm
  have dec := bound.decoded
  rw [file,sq.final] at dec
  cases dec
  rw [Pin.interface,sq.original,Option.any_some,hit,Option.any_some] at abi
  have sig := of_decide_eq_true (Bool.and_eq_true_iff.mp abi).1
  have result {u} (simulation : Simulation (original a t) p.widths u) :
      Refinement p (original a t) sub.image u := by
    obtain ⟨paths,run⟩ := through_release simulation sq
    exact ⟨paths,sub,hit,rfl,file,nameEq,sig,native abi route run⟩
  exact ⟨(of_decide_eq_true same).1,t,_,model,h,lock,of_decide_eq_true profile,denotes,sim,sq,done,
    result sim,result (reflects h)⟩

theorem Grounded.released (h : Grounded a s p hash digest t d model) (x : Words) :
    ∃ n st w, Runs t.plan.reference (x 0 % a.review.key.input.bound) n ∧
      WideReachable d.image.code (Replay.start (original a t).entry p.widths x)
        (.stop st (.returned (.word n)),w) := by
  obtain ⟨_,ref,exec⟩ := runs h.authority x
  obtain ⟨st,w,last⟩ := exec.finish .start
  exact ⟨_,st,w,ref,((h.edits.paths x).visits _).mpr last.wide⟩

def replay (kind : String) (a : Packet) (p q : Pin) (hash : Hash) (digest : Digest) :=
  (stage kind).any fun s => check a s p q hash digest

theorem replayed (ok : replay kind a p q hash digest) :
    ∃ s, stage kind = some s ∧ q = p ∧ ∃ t d model, Grounded a s p hash digest t d model := by
  obtain ⟨_,selected,pass⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨_,selected,sound pass⟩

end X64

namespace Wasm
open Oath.Wasm Oath.Wasm.Replay
open GroundGate (Digest)
variable {p q : Pin} {digest : Digest} {s : SourceStage} {hash : Hash}

theorem runs (h : Authority a name ws v t) (c : Call) (args : Replay.Fits ws c.words) :
    ∃ n, Runs t.plan.reference (c.get 0) n ∧
      Execution (original a t).image.code (c.start (original a t).entry) (.returned (.word n)) := by
  rw [h.widths] at args
  obtain ⟨words,mode⟩ := c
  change Replay.Fits _ words at args
  cases args with
  | cons small rest =>
    cases rest
    rename_i x
    obtain ⟨n,_,ref,exec⟩ := h.runs _ small.2
    have eq : BIR.start (implementation a.review t.plan).layout x mode =
        Call.start ⟨[x],mode⟩ (original a t).entry := by
      rw [h.start]
      unfold Call.start realize
      congr 4
      funext l
      cases l with
      | reg => rfl
      | slot i =>
        cases i with
        | zero => simp only [BIR.first,ite_true]; rfl
        | succ => rfl
    exact ⟨n,ref,eq ▸ exec mode⟩

def reference (t : Receipt) (ws : List Nat) : Meaning :=
  source ws fun c j => ∃ n st w, Runs t.plan.reference (c.get 0) n ∧
    j = (.stop st (.returned (.word n)),w)

theorem reflects (h : Authority a name ws v t) :
    Refines (reference t ws) (bir ws (original a t).entry (original a t).image.code) := by
  intro c args
  obtain ⟨n,ref,run⟩ := runs h c args.1
  refine ⟨args.1,?_⟩
  rintro _ ⟨seen,st,e,w,rfl⟩
  exact ⟨n,st,w,ref,by rw [run.unique (reached h.plain seen)]⟩

theorem covered (h : Authority a name ws v t) : Covered ws v := by
  intro _ read
  cases Option.some.inj (h.read.symm.trans read)
  apply covers h.read h.plain h.valid
  rintro _ ⟨c,args,rfl⟩
  obtain ⟨_,_,run⟩ := runs h c args
  exact ⟨_,run⟩

def policy (a : Packet) (p : Pin) (hash : Hash) :=
  match p.lock with
  | none => decide (a.review.role = Role.base)
  | some l => decide (p.source.target = Oath.Source.Target.linux64) &&
      locked a hash l.snapshot l.statements l.reference l.referenceName
        l.hash l.input l.result l.interval l.witness

def gate (a : Packet) (s : SourceStage) (p : Pin) (hash : Hash) :=
  authorizePDO a p.name p.widths p.links.verified && policy a p hash && canonical p &&
  s.check p.source p.links.verified.original p.widths &&
  s.check p.web p.links.release.original p.widths &&
  p.links.valid p.source.target (octets p.symbol) p.widths

def check (a : Packet) (s : SourceStage) (p q : Pin) (hash : Hash) (digest : Digest) :=
  gate a s p hash && decide (q = p) && p.profile &&
    LLVM.Fallback.publish (consumer p digest (gate a s p hash)) p.key p.offer p.sent (p.stage digest)

theorem residual (ok : a.check = some t) (used : l ∈ t.evidence.residual) :
    check a s p q hash digest = false := by
  rw [check,gate,refuse_pdo ok used]
  rfl

structure Grounded (a : Packet) (s : SourceStage) (p : Pin) (hash : Hash) (digest : Digest)
    (t : Receipt) (b d : V31.Module) (src web : Meaning) : Prop where
  authority : Authority a p.name p.widths p.links.verified t
  lock : policy a p hash
  profile : canonical p
  host : s.denotes p.source (original a t) p.widths src
  release : s.denotes p.web b p.widths web
  edits : Square p.links p.source.target (octets p.symbol) p.widths (original a t) b d
  delivery : Delivered p digest true
  sourceBinary : Refinement p d src
  releaseBinary : Refinement p d web
  checkedBinary : Refinement p d (reference t p.widths)

theorem sound (ok : check a s p q hash digest) :
    q = p ∧ ∃ t b d src web, Grounded a s p hash digest t b d src web := by
  obtain ⟨tests,pub⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨tests,profile⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨pass,same⟩ := Bool.and_eq_true_iff.mp tests
  rw [pass] at pub
  obtain ⟨_,_,recheck,_,selected,valid,install,_⟩ := LLVM.Fallback.published pub
  have done : Delivered p digest true :=
    ⟨(Bool.and_eq_true_iff.mp pub).2,recheck,selected,valid,
      of_decide_eq_true (Bool.and_eq_true_iff.mp install).1,install⟩
  obtain ⟨tests,link⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨tests,web⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨tests,host⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨tests,canonicalPin⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨pdo,lock⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨t,h⟩ := authorize_sound pdo
  obtain ⟨_,b,d,sq⟩ := Replay.square (covered h) link
  cases Option.some.inj (h.read.symm.trans sq.original)
  obtain ⟨src,first,run⟩ := s.sound host h.read
  obtain ⟨web,last,exec⟩ := s.sound web sq.before
  obtain ⟨sub,found,bound,_⟩ := done.validated
  have file : sub.bir = p.links.release.candidate :=
    congrArg (fun l : GroundGate.Leaf => l.release.candidate) (List.cons.inj bound.leaves).1.symm
  have symbol : sub.symbol = Replay.octets p.symbol :=
    congrArg Replay.octets (List.cons.inj bound.exports).1.symm
  have dec := bound.decoded
  rw [file,sq.final] at dec
  cases dec
  have result {u} (ref : Refines u (bir p.widths b.entry b.image.code)) :
      Refinement p sub.image u := by
    have paths := ref.trans sq.second
    exact ⟨paths,target found bound (by rw [symbol]; exact sq.output) paths profile done.recheck⟩
  exact ⟨of_decide_eq_true same,t,b,_,src,web,h,lock,canonicalPin,first,last,sq,done,
    result (run.trans sq.first),result exec,result ((reflects h).trans sq.first)⟩

def replay (kind : String) (a : Packet) (p q : Pin) (hash : Hash) (digest : Digest)
    (receipt : List (List Nat)) :=
  decide (receipt = p.measure kind digest) && (stage kind).any fun s => check a s p q hash digest

theorem replayed (ok : replay kind a p q hash digest receipt) :
    receipt = p.measure kind digest ∧ ∃ s, stage kind = some s ∧ q = p ∧
      ∃ t b d src web, Grounded a s p hash digest t b d src web := by
  obtain ⟨same,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,selected,pass⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨of_decide_eq_true same,_,selected,sound pass⟩

end Wasm
end OathKernel.GroundBridge
