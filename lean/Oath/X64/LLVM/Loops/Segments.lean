import Oath.X64.LLVM.Loops.MemoryRows

/- The source ends a segment on entry to the loop body (after the
   condition), or at an observable exit. Each segment includes at least
   one actual transition, including when a cut has an immediate back edge. -/
namespace Oath.X64.LLVM.Loops
open Oath.BIR.Generic
open Oath.Ground (Path)
set_option backward.match.sparseCases false

def collect (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | x::xs => do return (← f x) ++ (← collect f xs)

theorem collected {f : α → Option (List β)} (ok : collect f xs = some ys) (mem : x ∈ xs) :
    ∃ zs, f x = some zs ∧ ∀ z ∈ zs, z ∈ ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨a,step,b,tail,eq⟩ := Option.bind_eq_some_iff.mp ok |>.imp fun _ h =>
      And.intro h.1 (Option.bind_eq_some_iff.mp h.2)
    cases eq
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨a,step,fun _ h => List.mem_append_left _ h⟩
    obtain ⟨zs,ok,sub⟩ := ih tail m
    exact ⟨zs,ok,fun _ h => List.mem_append_right _ (sub _ h)⟩

def more (cut : Nat) (k : Cursor → Option (List Row)) (r : Row) : Option (List Row) :=
  match r.next with
  | .stop _ => some [r]
  | .run s => if s.block = cut ∧ s.pc = 0 then some [r]
    else k ⟨r.facts,r.events,r.fresh,s⟩

def segment (p : Code) (id cut : Nat) : Nat → Cursor → Option (List Row)
  | 0,_ => none
  | k+1,c => do
    let i ← fetch p ⟨id,c.store.block,c.store.pc⟩
    let rs ← row c i.action
    collect (more cut (segment p id cut k)) rs.val

theorem segment_ok {id : Nat} (ok : segment p id cut k c = some rs)
    (env : TrueAt c.facts ρ) (tr : Trace ρ init c.events h)
    (r : Models ρ h u c.store) (mode : BIR.Mode) :
    ∃ t ∈ rs, ∃ σ n j, Same c.fresh ρ σ ∧
      Path (Pulse p) (source id mode c.store u) (n+1) j ∧ Ends id mode σ init t j := by
  induction k generalizing c rs ρ h u with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨i,hit,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rows,_,all⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨t,mem,σ,j,same,le,step,done⟩ := rows.property (mode := mode) hit rfl env tr r
    obtain ⟨zs,tail,sub⟩ := collected all mem
    have last (eq : some [t] = some zs) : t ∈ rs := sub _ (Option.some.inj eq ▸ List.mem_cons_self)
    unfold more at tail
    split at tail
    · exact ⟨_,last tail,_,0,_,same,.more .nil step,done⟩
    · next s dst =>
      split at tail
      · exact ⟨_,last tail,_,0,_,same,.more .nil step,done⟩
      · obtain ⟨v,facts,trace,endAt⟩ := done
        rw [dst] at endAt
        obtain ⟨words,rfl,rel⟩ := endAt
        obtain ⟨a,member,τ,n,b,other,path,final⟩ := ih tail facts trace rel
        have eq : Same c.fresh ρ τ := ⟨same.1.trans other.1,
          fun i lt => (same.2 i lt).trans (other.2 i (Nat.lt_of_lt_of_le lt le))⟩
        have joined := Ground.join (.more .nil step) path
        exact ⟨a,sub _ member,τ,1+n,b,eq,joined,final⟩

end Oath.X64.LLVM.Loops
