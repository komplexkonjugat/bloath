import Oath.X64.LLVM.Install

/- Only the prefix of replies consumed so far is fixed. Keep the
   simulation for every extension of that prefix. An arbitrary Machine
   successor supplies the next reply, including a different permitted
   NaN payload on each dynamic production. -/
namespace Oath.X64.LLVM.Arch
open GroundProgress (Words)
open Replay (Host)
open Oath.Ground (Path)
set_option backward.match.sparseCases false
variable {b : World} {h : Host} {a : ABI} {s t : Replay.State} {u : Words}

def Fetched (e : Target.Image) (s : Replay.State) (l : Line) :=
  l ∈ e.lines ∧ s.cpu.core.pc = l.pc ∧ s.cpu.core.mem.fetch l.pc = some l.inst

theorem Fetched.unique (file : Target.read elf name = some e)
    (x : Fetched e s l) (y : Fetched e s r) : l = r := by
  have part := (Target.decoded file).2.2.1
  have pc := x.2.1.symm.trans y.2.1
  have read := x.2.2
  have edge := Target.edge_of_member part l x.1
  rw [pc] at read edge
  have same := Option.some.inj (read.symm.trans y.2.2)
  rw [same] at edge
  have op := Option.some.inj (edge.symm.trans (Target.edge_of_member part _ y.1))
  cases l; cases r; cases pc; cases same; cases op; rfl

def At (b : World) (h : Host) (a : ABI) (s : Replay.State) (k : Nat) (u : Words) :=
  ∃ n node, Path (GroundProgress.Edge b.image a b.arg.word b.stale) .enter n (.live u k node) ∧
    GroundProgress.safe b.image a b.stale (.live u k node) ∧ Mapped (b.tape u) h a s node

def Frontier (b : World) (h : Host) (a : ABI) (s : Replay.State) (k : Nat) :=
  ∃ tape : Words, ∀ u : Words, (∀ i, i < s.serial → u i = tape i) → At b h a s k u

theorem initial (init : Installed b h a) (tree : Target.tree b.image a b.stale = some summary) :
    Frontier b h a {cpu := b.start} (Target.budget b.image) := by
  refine ⟨b.arg.reply,fun u _ => ⟨1,_,.more .nil (.schedule u),⟨summary,tree⟩,?_⟩⟩
  exact (init.tape u).initial

theorem At.positive (atPC : At b h a s k u) (live : s.done = false) : 0 < k := by
  obtain ⟨_,node,_,safe,map⟩ := atPC
  cases node with
  | stop => exact False.elim (Bool.false_ne_true (live.symm.trans map.1))
  | run =>
    obtain ⟨_,read⟩ := safe
    cases k <;> first | contradiction | exact Nat.zero_lt_succ _

def Response (b : World) (h : Host) (s : Replay.State) (l : Line) (p : Plan) (m : Machine) :=
  Replay.finish b.image h l {s with cpu := m,serial := s.serial+Replay.count p}

theorem At.run (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (atPC : At b h a s (k+1) u) (live : s.done = false) :
    ∃ l p, Fetched b.image s l ∧ s.cpu.issue = .ok p ∧ Scalar p ∧ ∃ t,
      Response b h s l p (commit (u s.serial) p) = some t ∧
      t.serial = s.serial+Replay.count p ∧ At b h a t k u := by
  obtain ⟨n,node,path,safe,map⟩ := atPC
  cases node with
  | stop => exact False.elim (Bool.false_ne_true (live.symm.trans map.1))
  | run f =>
    obtain ⟨summary,ok⟩ := safe
    obtain ⟨mv,tail,hit,next,_⟩ := explored ok (b.tape u).arg
    obtain ⟨l,mem,pc,fetch,p,op,scalar,t,post,serial,rel⟩ := issue
      (b := b.tape u) (h := h) file host map hit
    exact ⟨l,p,⟨mem,pc,fetch⟩,op,scalar,t,post,serial,n+1,_,.more path (.execute hit),⟨tail,next⟩,rel⟩

-- Each raw Step has a defined post-call response. Thus a failed service
-- check cannot silently remove one of the machine's possible successors.
def Enabled (b : World) (h : Host) (s : Replay.State) (post : Replay.State → Prop) :=
  ∃ l p, Fetched b.image s l ∧ s.cpu.issue = .ok p ∧
    ∀ m, s.cpu.Step m → ∃ t, Response b h s l p m = some t ∧ post t

theorem Frontier.next (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (ok : Frontier b h a s (k+1)) (live : s.done = false) :
    Enabled b h s (fun t => Frontier b h a t k) := by
  obtain ⟨tape,all⟩ := ok
  obtain ⟨l,p,fetch,op,scalar,_⟩ := (all tape (fun _ _ => rfl)).run file host live
  refine ⟨l,p,fetch,op,?_⟩
  intro m step
  obtain ⟨reply,rfl⟩ := (scheduled op scalar).mp step
  let updated : Words := fun i => if i = s.serial then reply else tape i
  have run (u : Words) (agree : ∀ i, i < s.serial+Replay.count p → u i = updated i) :
      ∃ t, Response b h s l p (commit reply p) = some t ∧
        t.serial = s.serial+Replay.count p ∧ At b h a t k u := by
    have old (i) (lt : i < s.serial) : u i = tape i :=
      (agree i (Nat.lt_of_lt_of_le lt (Nat.le_add_right ..))).trans (ite_eq_right (Nat.ne_of_lt lt))
    obtain ⟨r,q,line,plan,_,t,post,serial,rel⟩ := (all u old).run file host live
    cases fetch.unique file line
    cases Except.ok.inj (op.symm.trans plan)
    have eq : commit (u s.serial) p = commit reply p := by
      cases p with
      | exact => rfl
      | produce =>
        rw [agree _ (Nat.lt_succ_self _)]
        simp only [updated,ite_true]
    rw [eq] at post
    exact ⟨_,post,serial,rel⟩
  obtain ⟨t,post,serial,_⟩ := run updated (fun _ _ => rfl)
  refine ⟨t,post,updated,?_⟩
  intro u agree
  rw [serial] at agree
  obtain ⟨v,out,_,rel⟩ := run u agree
  cases Option.some.inj (out.symm.trans post)
  exact rel

theorem Enabled.must (file : Target.read elf name = some b.image) (live : s.done = false)
    (ok : Enabled b h s post) : Ground.must (Replay.Edge b.image h b.image.lines) s post := by
  obtain ⟨l,p,fetch,op,all⟩ := ok
  constructor
  · obtain ⟨m,step⟩ := (Machine.step_sound op).1
    obtain ⟨t,finish,_⟩ := all _ step
    exact ⟨t,live,l,fetch.1,fetch.2.1,fetch.2.2,p,m,op,step,finish⟩
  · rintro t ⟨_,r,mem,pc,read,q,m,plan,step,out⟩
    cases fetch.unique (r := r) file ⟨mem,pc,read⟩
    cases Except.ok.inj (op.symm.trans plan)
    obtain ⟨v,finish,safe⟩ := all m step
    cases Option.some.inj (finish.symm.trans out)
    exact safe

end Oath.X64.LLVM.Arch
