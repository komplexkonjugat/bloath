import Oath.X64.LLVM.Schedule

namespace Oath.X64.LLVM.Arch
open Oath.BIR.Generic (Wide)
open Oath.Ground (Path Eventually must)
open Replay (Host)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {a : ABI} {s : Replay.State} {src : BIR.Generic.V31.Module} {name : Octets}

def Agrees (src : BIR.Generic.V31.Module) (name : Octets) (b : World) (h : Host) (a : ABI)
    (s : Replay.State) :=
  ∃ o, Returned b h a s.cpu o ∧ ∀ mode, ∃ n j, Path (Wide src.image.code)
    ((entry src.entry name a).start (args b.arg a.inputs) mode) n j ∧ Source.sees mode j o

def steps (b : World) (h : Host) := Replay.Edge b.image h b.image.lines

-- A bound on the number of steps is derived from the validator. Neither
-- it nor the symbolic tree occurs in the architectural transition rule.
structure Refines (src : BIR.Generic.V31.Module) (name : Octets) (b : World) (h : Host) (a : ABI) :
    Prop where
  arguments : (entry src.entry name a).valid .linux (args b.arg a.inputs) = true
  live : Eventually (must (steps b h))
    (fun s => s.done = true ∧ Agrees src name b h a s) {cpu := b.start}
  prefixes : ∀ n s, Path (steps b h) {cpu := b.start} n s →
    ∃ k, n+k = Target.budget b.image ∧ Frontier b h a s k ∧
      (s.done = false → Enabled b h s (fun t => Frontier b h a t (k-1)))
  paths : ∀ n s, Path (steps b h) {cpu := b.start} n s → s.done = true → Agrees src name b h a s

theorem Frontier.stop (source : sourceTree src a = some summary)
    (tree : Target.tree b.image a b.stale = some summary)
    (ok : Frontier b h a s k) (done : s.done = true) : Agrees src name b h a s := by
  obtain ⟨tape,all⟩ := ok
  obtain ⟨_,node,path,_,map⟩ := all tape (fun _ _ => rfl)
  cases node with
  | run => exact False.elim (Bool.false_ne_true (map.1.symm.trans done))
  | stop ans =>
    obtain ⟨_,abi,depth,out⟩ := map
    refine ⟨ans.eval (b.tape tape).arg,⟨abi,depth,out⟩,fun mode => ?_⟩
    rw [seeded,← GroundProgress.fresh]
    exact GroundProgress.reflects source tree path rfl mode

theorem Frontier.remaining (ok : Frontier b h a s k) (live : s.done = false) : 0 < k := by
  obtain ⟨tape,all⟩ := ok
  exact (all tape (fun _ _ => rfl)).positive live

theorem Frontier.total (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (source : sourceTree src a = some summary) (tree : Target.tree b.image a b.stale = some summary)
    (ok : Frontier b h a s k) :
    Eventually (must (steps b h)) (fun s => s.done = true ∧ Agrees src name b h a s) s := by
  induction k generalizing s with
  | zero =>
    have done : s.done = true := by
      cases live : s.done
      · exact False.elim (Nat.lt_irrefl _ (ok.remaining live))
      · rfl
    exact .done _ ⟨done,ok.stop source tree done⟩
  | succ k ih =>
    cases live : s.done with
    | true => exact .done _ ⟨live,ok.stop source tree live⟩
    | false =>
      exact .step _ _ ((ok.next file host live).must file live) (fun _ f => ih f)

theorem track (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (root : Frontier b h a {cpu := b.start} (Target.budget b.image))
    (path : Path (steps b h) {cpu := b.start} n s) :
    ∃ k, n+k = Target.budget b.image ∧ Frontier b h a s k := by
  induction path with
  | nil => exact ⟨_,Nat.zero_add _,root⟩
  | more _ step ih =>
    obtain ⟨k,rank,ok⟩ := ih
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ (ok.remaining step.1))
    | succ k =>
      refine ⟨k,?_,((ok.next file host step.1).must file step.1).2 _ step⟩
      rw [Nat.succ_add,← Nat.add_succ,rank]

theorem refinement (file : Target.read elf name = some b.image) (init : Installed b h a)
    (source : sourceTree src a = some summary) (tree : Target.tree b.image a b.stale = some summary) :
    Refines src name b h a := by
  have root := initial init tree
  refine ⟨admitted ..,root.total file init.host source tree,?_,?_⟩
  · intro n s path
    obtain ⟨k,rank,ok⟩ := track file init.host root path
    refine ⟨k,rank,ok,?_⟩
    intro live
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ (ok.remaining live))
    | succ => exact ok.next file init.host live
  · intro n s path done
    obtain ⟨_,_,ok⟩ := track file init.host root path
    exact ok.stop source tree done

end Oath.X64.LLVM.Arch
