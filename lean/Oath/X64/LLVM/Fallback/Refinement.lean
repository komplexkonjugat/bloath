import Oath.X64.LLVM.Fallback.Validate

/- Keep the installation premises of each architecture theorem. In
   particular the structural wrapper has its own TLS resolver and its
   body may use a contracted allocator or nondeterministic FP replies.
   No replay fuel or concrete invocation is a premise of publication. -/
namespace Oath.X64.LLVM.Fallback
open Ground
open GroundGate (Key Route)
open Structural
set_option backward.match.sparseCases false

def Optimized (s : Subject) (elf : Bytes) : Prop :=
  (∃ c, LLVM.check s.bir elf s.symbol = some c ∧ c.source = s.image ∧
    ∀ b h, b.image = c.image → Arch.Installed b h c.abi →
      Arch.Refines s.image s.symbol b h c.abi) ∨
  (∃ c, Loops.check s.bir elf s.symbol = some c ∧ c.source = s.image ∧
    ∀ b h xs, b.image = c.image → Arch.Installed b h c.interface.abi →
      Loops.Safe b (Loops.bottom b.image) b.start.core.mem →
      Loops.Domain c.interface b (Loops.bottom b.image) xs →
      ∀ mode, Loops.Arch.Refines c s.symbol b h xs mode) ∨
  (∃ c, Calls.check s.bir elf s.symbol = some c ∧ c.source = s.image ∧
    ∀ b h, b.image = c.image → Arch.Installed b h c.abi →
      Loops.Safe b (-4096) b.start.core.mem → Calls.Loaded b →
      Calls.Arch.Refines c s.symbol b h)

-- Ordinary steps stop at the caller's return PC. Heap steps include
-- imported services; numeric steps also admit the extra FP instructions.
-- The source path may stutter. It starts at the selected frozen entry.
def Prefixes (p : DSO.Plan) (t : Numeric.Binary) : Prop :=
  ∀ (a : DSO.Call) start, DSO.Entered a.thread a.caller start →
  match p with
  | .storage q => ∀ e, Storage.prepare DSO.bodyPC q t.toText (a.storage start) = some e →
    let c : Storage.Context := ⟨q,e,a.args⟩
    Storage.Safe c a.bound (Storage.start q (a.storage start) a.bound) →
    ∀ n y, Path (fun x z => x.core.pc ≠ e.stop ∧ Machine.Step x z) start n y →
      ∃ j i, Path (Structural.Source e.program) (q.exportFn.start a.args .frozen) j i ∧
        Storage.Related c a.bound y i
  | .heap q => ∀ c, Heap.prepare DSO.bodyPC q t.toText (a.heap start) = some c →
    ∀ provider, Heap.Contract c.rt provider →
    Heap.Safe c a.bound (Heap.start q (a.heap start) a.bound) →
    ∀ n y, Path (c.Step provider) (Heap.clean start) n y →
      ∃ j i, Path (Structural.Source c.image.program) (q.exportFn.start a.args .frozen) j i ∧
        Heap.Related c a.bound y i
  | .numeric q => ∀ c, Numeric.prepare DSO.bodyPC q t (a.numeric start) = some c →
    let init := Numeric.start q (a.numeric start) a.bound
    Numeric.Safe c a.bound init → ∀ n y, Path (Numeric.Run c) start n y →
      ∃ j d, Path (BIR.Generic.Wide c.plan.program.code) init.source j d.source ∧
        d.machine = y ∧ Numeric.Safe c a.bound d

theorem prefixes (p : DSO.Plan) (t : Numeric.Binary) : Prefixes p t := by
  intro a start _
  cases p with
  | storage q =>
    intro e _ c safe n y path
    have rel : Storage.Related c a.bound start (q.exportFn.start a.args .frozen) :=
      ⟨_,safe,rfl,rfl⟩
    obtain ⟨j,i,src,after,_⟩ := Ground.track (Storage.link c a.bound) rel path
    exact ⟨j,i,src,after⟩
  | heap q =>
    intro c _ provider runtime safe n y path
    have rel : Heap.Related c a.bound (Heap.clean start) (q.exportFn.start a.args .frozen) :=
      ⟨_,safe,rfl,rfl⟩
    obtain ⟨j,i,src,after,_⟩ := Ground.track (Heap.link runtime a.bound) rel path
    exact ⟨j,i,src,after⟩
  | numeric q =>
    intro c _ init safe n y path
    obtain ⟨d,j,eq,_,after,src,_⟩ := Numeric.forward safe path
    exact ⟨j,d,src,eq,after⟩

def Shared (s : Subject) (elf : Bytes) : Prop :=
  DSO.emitElf s.image = some elf ∧ DSO.ValidatorAccepts s.image elf ∧
    ∃ p t, DSO.Correspondence s.image elf p t ∧ Prefixes p t

def Refines (k : Key) (r : Route) (elf : Bytes) : Prop :=
  ∃ s, resolve k = some s ∧ Bound k s ∧ Preserves s ∧
    match r with
    | .llvm => Optimized s elf
    | .structural => Shared s elf

theorem fast_sound (k elf h) (ok : fast k elf h = true) : Refines k .llvm elf := by
  obtain ⟨s,hit,pass⟩ := (Option.any_eq_true ..).mp ok
  have bind := resolved hit
  refine ⟨s,hit,bind,bind.preserved,?_⟩
  simp only [Bool.or_eq_true] at pass
  rcases pass with (scalar|loop)|calls
  · obtain ⟨c,check,corr⟩ := LLVM.validated scalar
    have eq := Option.some.inj (corr.decoded.symm.trans bind.decoded)
    exact .inl ⟨c,check,eq,eq ▸ corr.architectural⟩
  · obtain ⟨c,check,corr⟩ := Loops.validated loop
    exact .inr (.inl ⟨c,check,Option.some.inj (corr.decoded.symm.trans bind.decoded),corr.architectural⟩)
  · obtain ⟨c,check,corr⟩ := Calls.validated calls
    exact .inr (.inr ⟨c,check,Option.some.inj (corr.decoded.symm.trans bind.decoded),corr.architectural⟩)

theorem structural_sound (k elf h) (ok : structural k elf h = true) : Refines k .structural elf := by
  obtain ⟨s,hit,valid⟩ := (Option.any_eq_true ..).mp ok
  have emitted := DSO.validation_iff.mp valid
  obtain ⟨p,t,corr⟩ := DSO.corresponds emitted
  exact ⟨s,hit,resolved hit,(resolved hit).preserved,emitted,valid,p,t,corr,prefixes p t⟩

theorem publication (ok : (build source k offer).output = some (r,elf)) :
    source k = true ∧ Refines k r elf ∧
      (GroundFallback.due (driver source) k offer = true → r = .structural ∧
        emit k = some (elf,()) ∧ structural k elf () = true) := by
  obtain ⟨yes,sound,slow⟩ := GroundFallback.publication (G := Refines)
    (d := driver source) fast_sound structural_sound ok
  refine ⟨yes,sound,fun h => ?_⟩
  obtain ⟨rfl,⟨⟩,built,pass⟩ := slow h
  exact ⟨rfl,built,pass⟩

end Oath.X64.LLVM.Fallback
