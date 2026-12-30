import Oath.X64.Replay.Domain

namespace Oath.X64.Replay
open Oath.BIR.Generic (Config Wide)
open Oath.Ground (Eventually must)
open LLVM.Arch (Installed Returned)
set_option backward.match.sparseCases false
variable {id : Nat} {b : LLVM.Arch.World} {h : LLVM.Replay.Host}

private theorem observed (seen : LLVM.Source.sees .frozen j o) :
    Structural.observe j = some o := by
  obtain ⟨_,e,_,rfl⟩ := LLVM.Loops.observed seen
  cases e with
  | returned v =>
    cases v <;> cases o <;> try contradiction
    rw [show _ = _ from seen]; rfl
  | trap =>
    cases o <;> try contradiction
    rw [seen.1]; rfl
  | denied =>
    cases o <;> try contradiction
    exact nomatch seen.2
  | _ => cases o <;> contradiction

private theorem nested (seen : LLVM.Calls.Sees p .frozen j o) :
    Structural.observe j = some o := by
  cases o with
  | normal => obtain ⟨_,_,rfl⟩ := seen; rfl
  | trap =>
    obtain ⟨_,_,_,rfl⟩ := seen
    unfold BIR.Generic.terminalExit
    split
    · split <;> rfl
    · rfl

-- A source termination proof need not come as a closed tick certificate.
-- Reuse the loop rank with Wide termination, including the final RET.
private theorem loop_live {c : LLVM.Loops.Certificate}
    (ok : LLVM.Loops.Checked bir elf name c) (image : b.image = c.image)
    (init : Installed b h c.interface.abi)
    (safe : LLVM.Loops.Safe b (LLVM.Loops.bottom b.image) b.start.core.mem)
    (domain : LLVM.Loops.Domain c.interface b (LLVM.Loops.bottom b.image) xs)
    (ends : Eventually (must (Wide c.source.image.code)) Stopped (c.entry name b xs .frozen)) :
    Eventually (must (LLVM.Loops.Step b.image h)) (fun s => s.done = true) {cpu := b.start} := by
  have cuts := ok.cuts b.stale
  rw [← image] at cuts
  obtain ⟨lo,body,first⟩ := LLVM.Loops.certified cuts
  have v : LLVM.Loops.Verified b h c.source.image.code c.source.entry c.interface.abi
      (c.loop b.stale) (c.interface.seed b.image b.stale) :=
    ⟨⟨_,_,ok.file.trans (congrArg some image.symm)⟩,init.host,first,body⟩
  refine drain (widen (v.link .frozen) (fun p => p.1)) _ ?_ ?_ ends
  · intro s i r
    cases done : s.done with
    | true => exact .inl rfl
    | false =>
      obtain ⟨_,_,_,edge,_⟩ := v.next (mode := .frozen) r done
      exact .inr ⟨_,edge.enabled.1⟩
  · refine ⟨0,.inl ⟨LLVM.Loops.entry_ok (LLVM.Loops.signature_ok ok.signature).2.1 init
      (lo.symm ▸ domain) (lo.symm ▸ safe) _ _ _,?_⟩⟩
    unfold LLVM.Loops.Interface.seed
    cases c.interface.view <;> rfl

def Optimized (a : Model) (s : LLVM.Fallback.Subject) (elf : Bytes) :=
  (∃ c, LLVM.check s.bir elf s.symbol = some c ∧ c.source = s.image ∧
    ∀ b h, b.image = c.image → Installed b h c.abi →
      Invocation a b.arg.word (LLVM.Arch.steps b h) {cpu := b.start} (fun t => t.done = true)
        (fun t => Returned b h c.abi t.cpu)) ∨
  (∃ c, LLVM.Loops.check s.bir elf s.symbol = some c ∧ c.source = s.image ∧
    ∀ b h, b.image = c.image → Installed b h c.interface.abi →
      LLVM.Loops.Safe b (LLVM.Loops.bottom b.image) b.start.core.mem →
      Invocation a (loopWords b.arg) (LLVM.Loops.Step b.image h) {cpu := b.start} (fun t => t.done = true)
        (fun t => Returned b h c.interface.abi t.cpu)) ∨
  (∃ c, LLVM.Calls.check s.bir elf s.symbol = some c ∧ c.source = s.image ∧
    ∀ b h, b.image = c.image → Installed b h c.abi →
      LLVM.Loops.Safe b (-4096) b.start.core.mem → LLVM.Calls.Loaded b →
      Invocation a b.arg.word (LLVM.Calls.Step b.image h) {state := {cpu := b.start}}
        (fun t => t.state.done = true) (fun t => Returned b h c.abi t.state.cpu))

theorem optimized {s : LLVM.Fallback.Subject} (chosen : LLVM.Fallback.Optimized s elf)
    (sig : Signature s.image s.symbol id ws)
    (runs : ∀ x, ReleaseRun a x s.image.image.code (start id ws x)) :
    Optimized a s elf := by
  rcases chosen with ⟨c,check,same,arch⟩|⟨c,check,same,arch⟩|⟨c,check,same,arch⟩
  · refine .inl ⟨c,check,same,?_⟩
    intro b h image init
    obtain ⟨_,_,_,_,abi⟩ := (LLVM.sound check).exportField
    rw [same] at abi
    have args := scalar_entry sig abi b.arg
    have v := arch b h image init
    refine ⟨?_,fun _ => eventually_map (fun _ z => z.1) v.live⟩
    intro n t path done
    obtain ⟨o,ret,all⟩ := v.paths n t path done
    obtain ⟨_,j,src,out⟩ := all .frozen
    rw [args] at src
    exact ⟨o,ret,(runs b.arg.word).reflects o ⟨j,visited src,observed out⟩⟩
  · refine .inr (.inl ⟨c,check,same,?_⟩)
    intro b h image init safe
    obtain ⟨_,_,_,_,abi,_⟩ := (LLVM.Loops.sound check).exportField
    rw [← same] at sig
    obtain ⟨view,args⟩ := loop_entry (c := c) sig abi b []
    have domain : LLVM.Loops.Domain c.interface b (LLVM.Loops.bottom b.image) [] := by
      intro impossible; rw [view] at impossible; contradiction
    have run := runs (loopWords b.arg)
    rw [← same,← args] at run
    refine ⟨?_,fun term => loop_live (LLVM.Loops.checked check).1 image init safe domain (run.live term)⟩
    intro n t path done
    obtain ⟨o,_,_,_,_,ret,out,src,_⟩ := (arch b h [] image init safe domain .frozen).paths n t path done
    exact ⟨o,ret,run.reflects o ⟨_,visited src,observed out⟩⟩
  · refine .inr (.inr ⟨c,check,same,?_⟩)
    intro b h image init safe loaded
    obtain ⟨_,_,_,_,abi⟩ := (LLVM.Calls.sound check).exportField
    rw [← same] at sig
    have args : c.start s.symbol b.arg .frozen = start id ws b.arg.word := scalar_entry sig abi b.arg
    have v := arch b h image init safe loaded
    refine ⟨?_,fun _ => eventually_map (fun _ z => z.1) v.live⟩
    intro n t path done
    obtain ⟨o,ret,all⟩ := v.paths n t path done
    obtain ⟨_,j,src,out⟩ := all s.symbol .frozen
    rw [same,args] at src
    exact ⟨o,ret,(runs b.arg.word).reflects o ⟨j,visited src,nested out⟩⟩

end Oath.X64.Replay
