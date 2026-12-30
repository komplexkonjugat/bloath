import Oath.X64.LLVM.Loops.Substitute

/- The bound limits the length of one target segment, never the number
   of loop iterations. Its operational meaning is the number of decoded
   instructions still separating the machine from the next cut or RET. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Image)
open Replay (Host)
set_option backward.match.sparseCases false

def travel (e : Image) (a : ABI) (c : Context) (pc : Nat) :
    Nat → Frame → Option (Node Frame)
  | 0,_ => none
  | k+1,s => do
    let node ← issue e a c s
    match node with
    | .run f => if f.file.pc = pc then some node else travel e a c pc k f
    | .stop _ => some node

def boundary (pc : Nat) (s : Replay.State) := s.done || s.cpu.core.pc == pc

def Framed (b : World) (lo : Int) (s : Replay.State) :=
  ∀ q, Outside b lo q → s.cpu.core.mem.cell q = b.start.core.mem.cell q

inductive Journey (b : World) (h : Host) (lo : Int) (pc : Nat) (post : Replay.State → Int → Prop) :
    Replay.State → Int → Nat → Prop
  | endAt : boundary pc s = true → post s p → Journey b h lo pc post s p 0
  | more : boundary pc s = false → Framed b lo s →
      Next b.image h s t → ProbeEdge b.sp b.image lo s t p z →
      Journey b h lo pc post t z n → Journey b h lo pc post s p (n+1)

variable {b : World} {h : Host} {a : ABI} {c : Context} {s q : Replay.State} {t : Heap}
  {r : Frame} {e : Image} {P Q : Replay.State → Int → Prop}

theorem Journey.map (v : Journey (withArgs b ρ) h lo pc P s p n) (f : ∀ s p, P s p → Q s p) :
    Journey b h lo pc Q s p n := by
  induction v with
  | endAt cut post => exact .endAt cut (f _ _ post)
  | more cut frame step edge _ ih => exact .more cut frame step edge ih

theorem travel_ok (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (env : TrueAt c.facts b.arg) (live : s.done = false)
    (v : HoldsAt b c s.saved s.serial t r s.cpu) (ok : travel b.image a c pc k r = some u) :
    ∃ q n p, Next b.image h s q ∧ ProbeEdge b.sp b.image c.lo s q r.probed p ∧ n < k ∧
      Journey b h c.lo pc (fun z i => Result b h a c t z u ∧ ∀ f, u = .run f → i = f.probed) q p n := by
  induction k generalizing s r with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨node,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,step,edge,res⟩ := issue_ok file host env live v hit
    cases node with
    | stop =>
      cases rest
      exact ⟨q,0,_,step,edge,Nat.zero_lt_succ _,.endAt (Bool.or_eq_true_iff.mpr (.inl res.1))
        ⟨res,fun _ e => nomatch e⟩⟩
    | run f =>
      dsimp only at rest
      have here := res.2.rel.pc
      split at rest
      · next eq =>
        cases rest
        exact ⟨q,0,_,step,edge,Nat.zero_lt_succ _,.endAt
          (Bool.or_eq_true_iff.mpr (.inr ((Nat.beq_eq_true_eq ..).mpr (here.trans eq))))
          ⟨res,fun _ e => (Node.run.inj e) ▸ rfl⟩⟩
      · next ne =>
        obtain ⟨z,n,_,move,probe,lt,path⟩ := ih res.1 res.2 rest
        have away : boundary pc q = false := by
          rw [boundary,res.1,Bool.false_or,here]
          exact Bool.eq_false_iff.mpr (fun h => ne (Nat.eq_of_beq_eq_true h))
        exact ⟨q,n+1,_,step,edge,Nat.succ_lt_succ lt,.more away res.2.safe.caller move probe path⟩

-- This auxiliary function is used only to define the rank. The edge
-- relation itself is the raw architectural Step with the service rule.
def follow (e : Image) (h : Host) (s : Replay.State) : Option Replay.State := do
  let l ← e.lines.find? fun l => l.pc == s.cpu.core.pc
  let .ok (.exact m) := s.cpu.issue | none
  finish e h l {s with cpu := m}

theorem Next.followed (n : Next e h s q) :
    follow e h s = some q := by
  obtain ⟨_,l,m,_,op,reply,get⟩ := n
  rw [follow,get]
  simp only [bind,Option.bind,op]; exact reply

def distance (e : Image) (h : Host) (pc : Nat) : Nat → Replay.State → Nat
  | 0,_ => 0
  | k+1,s => if boundary pc s then 0 else
    match follow e h s with
    | some q => distance e h pc k q + 1
    | none => 0

theorem Journey.distance_eq (v : Journey b h lo pc P s p n) (room : n ≤ k) :
    distance b.image h pc k s = n := by
  induction v generalizing k with
  | endAt cut _ => cases k <;> simp only [distance,cut,ite_true]
  | more cut _ step _ _ ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [distance,cut,ite_eq_right Bool.false_ne_true,step.followed]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ room))

end Oath.X64.LLVM.Loops
