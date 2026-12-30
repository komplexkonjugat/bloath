import Oath.X64.LLVM.Calls.Check

/- The frontier remembers the original arguments through extensions of
   the word environment. In particular a fresh SIMD lane cannot replace
   an input before the linked source path is reconstructed at RET. -/
namespace Oath.X64.LLVM.Calls
open Oath.Ground (Path Eventually must)
open Arch (World BoundHost Installed Returned)
open Loops (Same withArgs Safe)
open Replay (Host)
open Structural.Numeric (Input)
set_option backward.match.sparseCases false

def Agrees (c : Certificate) (b : World) (h : Host) (s : Run) :=
  ∃ o, Returned b h c.abi s.state.cpu o ∧ Reflects c b.arg o

def Reserved (a : ABI) (k : Nat) := ∀ p ∈ a.inputs, p.slot < k

theorem ceiling (ps : List Input) (k : Nat) :
    let m := ps.foldl (fun x p => max x (p.slot+1)) k
    k ≤ m ∧ ∀ p ∈ ps, p.slot < m := by
  induction ps generalizing k with
  | nil => exact ⟨Nat.le_refl _,fun _ h => nomatch h⟩
  | cons p ps ih =>
    obtain ⟨le,small⟩ := ih (max k (p.slot+1))
    refine ⟨Nat.le_trans (Nat.le_max_left ..) le,fun q h => ?_⟩
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.le_trans (Nat.le_max_right ..) le
    · exact small _ mem

theorem original_args (r : Reserved a k) (v : Same k ρ σ) :
    args ρ a.inputs = args σ a.inputs := by
  apply List.map_congr_left
  intro p mem
  simp only [argument,Expr.eval,v.2 _ (r _ mem)]

def Frontier (c : Certificate) (b : World) (h : Host) (s : Run) (k : Nat) (p : Int) :=
  (s.state.done = true ∧ Safe b (-4096) s.state.cpu.core.mem ∧ Agrees c b h s) ∨
  ∃ f ρ, walk c k f = true ∧ Live (withArgs b ρ) f s ∧ f.mark = p ∧
    Reserved c.abi f.bank.fresh ∧ args b.arg c.abi.inputs = args ρ c.abi.inputs

variable {b : World} {h : Host} {c : Certificate} {s : Run} {p : Int} {k : Nat}

theorem initial (ok : Checked bir elf name c) (image : b.image = c.image)
    (init : Installed b h c.abi) (safe : Safe b (-4096) b.start.core.mem) :
    Frontier c b h {state := {cpu := b.start}} (budget c) 0 := by
  refine .inr ⟨seed c b.stale,b.arg,ok.covered _,⟨rfl,rfl,?_,.nil⟩,rfl,
    (ceiling _ 0).2,rfl⟩
  have rel := init.initial.2
  rw [image] at rel
  exact ⟨rel,safe,⟨(fun _ h => nomatch h),fun _ h => nomatch h⟩,
    (fun _ h => nomatch h),fun _ h => nomatch h⟩

theorem Frontier.next (v : Frontier c b h s k p) (image : b.image = c.image)
    (host : BoundHost b h) (loaded : Loaded b) (active : s.state.done = false) :
    0 < k ∧ Enabled b.image h s ∧ ∀ t, Step b.image h s t →
      ∃ z, ProbeEdge b.sp b.image s t p z ∧ Frontier c b h t (k-1) z := by
  rcases v with ⟨done,_⟩|⟨f,ρ,pass,live,rfl,valid,start⟩
  · exact False.elim (Bool.false_ne_true (active.symm.trans done))
  cases k with
  | zero => contradiction
  | succ k =>
    rw [walk] at pass
    obtain ⟨us,hit,all⟩ := Loops.any_some pass
    rw [← image] at hit
    have data : Loaded (withArgs b ρ) := ⟨loaded.code,loaded.data⟩
    obtain ⟨ready,next⟩ := advance_ok (b := withArgs b ρ) host data live hit
    refine ⟨Nat.zero_lt_succ _,ready,fun t step => ?_⟩
    obtain ⟨u,mem,σ,same,le,post,edge⟩ := next t step
    have child := List.all_eq_true.mp all _ mem
    have eq := start.trans (original_args valid same)
    refine ⟨_,edge,?_⟩
    cases u with
    | run g => exact .inr ⟨g,σ,child,post,rfl,fun _ mp => Nat.lt_of_lt_of_le (valid _ mp) le,eq⟩
    | stop ans =>
      obtain ⟨done,safe,env,out⟩ := post
      refine .inl ⟨done,Loops.safe_args safe b.arg,ans.eval σ,⟨out.abi,out.depth,out.outcome⟩,?_⟩
      intro name mode
      rw [Certificate.start,eq]
      exact agrees_ok (ρ := σ) (f := f) (ans := ans) env child name mode

theorem Frontier.total (v : Frontier c b h s k p) (image : b.image = c.image)
    (host : BoundHost b h) (loaded : Loaded b) :
    Eventually (must (Step b.image h)) (fun t => t.state.done = true ∧ Agrees c b h t) s := by
  induction k generalizing s p with
  | zero =>
    rcases v with ⟨done,_,agree⟩|⟨_,_,pass,_⟩
    · exact .done _ ⟨done,agree⟩
    · contradiction
  | succ k ih =>
    cases active : s.state.done with
    | true =>
      rcases v with ⟨_,_,agree⟩|⟨_,_,_,live,_⟩
      · exact .done _ ⟨active,agree⟩
      · exact False.elim (Bool.false_ne_true (live.active.symm.trans active))
    | false =>
      obtain ⟨_,enabled,next⟩ := v.next image host loaded active
      refine .step _ (Step b.image h s) ⟨enabled.1,fun _ e => e⟩ ?_
      intro t e
      obtain ⟨_,_,u⟩ := next _ e
      exact ih u

theorem track (image : b.image = c.image) (host : BoundHost b h) (loaded : Loaded b)
    (root : Frontier c b h {state := {cpu := b.start}} (budget c) 0)
    (path : Path (Step b.image h) {state := {cpu := b.start}} n s) :
    ∃ k z, n+k = budget c ∧ Frontier c b h s k z ∧
      Path (ProbedStep b.sp b.image h) ({state := {cpu := b.start}},0) n (s,z) := by
  induction path with
  | nil => exact ⟨_,_,Nat.zero_add _,root,.nil⟩
  | more _ step ih =>
    obtain ⟨k,p,rank,v,probes⟩ := ih
    obtain ⟨pos,_,next⟩ := v.next image host loaded step.1
    obtain ⟨z,edge,post⟩ := next _ step
    exact ⟨k-1,z,by rw [Nat.succ_add,← Nat.add_succ,show (k-1).succ = k from Nat.sub_add_cancel pos]; exact rank,
      post,.more probes ⟨step,edge⟩⟩

structure Arch.Refines (c : Certificate) (name : Octets) (b : World) (h : Host) : Prop where
  arguments : (entry c.source.entry name c.abi).valid .linux (args b.arg c.abi.inputs) = true
  live : Eventually (must (Step b.image h)) (fun t => t.state.done = true ∧ Agrees c b h t)
    {state := {cpu := b.start}}
  prefixes : ∀ n s, Path (Step b.image h) {state := {cpu := b.start}} n s →
    n ≤ budget c ∧ Safe b (-4096) s.state.cpu.core.mem ∧
    (s.state.done = false → Enabled b.image h s) ∧
    (∀ m plan, s.state.cpu.issue = .ok plan → (Raw s.state.cpu m ↔ s.state.cpu.Step m))
  probes : ∀ n s, Path (Step b.image h) {state := {cpu := b.start}} n s →
    ∃ z, Path (ProbedStep b.sp b.image h) ({state := {cpu := b.start}},0) n (s,z) ∧
      ∀ t, Step b.image h s t → ∃ w, ProbeEdge b.sp b.image s t z w
  paths : ∀ n s, Path (Step b.image h) {state := {cpu := b.start}} n s → s.state.done = true →
    Agrees c b h s

theorem refinement (ok : Checked bir elf name c) (image : b.image = c.image)
    (init : Installed b h c.abi) (safe : Safe b (-4096) b.start.core.mem) (loaded : Loaded b) :
    Arch.Refines c name b h := by
  have root := initial ok image init safe
  refine ⟨admitted ..,root.total image init.host loaded,?_,?_,?_⟩
  · intro n s path
    obtain ⟨k,z,rank,v,_⟩ := track image init.host loaded root path
    refine ⟨rank ▸ Nat.le_add_right ..,?_,fun a => (v.next image init.host loaded a).2.1,
      fun _ _ op => original op⟩
    rcases v with ⟨_,kept,_⟩|⟨_,_,_,live,_⟩
    · exact kept
    · exact Loops.safe_args live.valid.safe b.arg
  · intro n s path
    obtain ⟨_,z,_,v,probes⟩ := track image init.host loaded root path
    refine ⟨z,probes,fun t step => ?_⟩
    obtain ⟨w,edge,_⟩ := (v.next image init.host loaded step.1).2.2 t step
    exact ⟨w,edge⟩
  · intro n s path done
    obtain ⟨_,_,_,v,_⟩ := track image init.host loaded root path
    rcases v with ⟨_,_,agree⟩|⟨_,_,_,live,_⟩
    · exact agree
    · exact False.elim (Bool.false_ne_true (live.active.symm.trans done))

end Oath.X64.LLVM.Calls
