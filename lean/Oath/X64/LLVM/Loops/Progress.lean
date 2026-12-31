import Oath.X64.LLVM.Loops.Discover

/- Only use determinism for the ticks of the integer fragment. In
   particular a target cannot select one of several floating replies by
   passing an expression to the validator. Infinite runs are constructed
   from the two actual step functions, without a choice of witnesses. -/
namespace Oath.X64.LLVM.Loops
open Oath.BIR.Generic (Code Config Wide Execution dispatch)
open Oath.Ground (Path Eventually must)
open Arch
open Replay (Host)
set_option backward.match.sparseCases false

variable {b : World} {h : Host} {a : ABI} {s q : Replay.State} {id : Nat} {p : Code}
  {i j k : Config} {mode : BIR.Mode} {d : Loop} {x : Point}

def integerCode (p : Code) := p.all fun item => !item.2.action.floating

theorem ordinary_step (int : integerCode p) (e : Wide p i j) :
    BIR.Generic.Step (dispatch p) i j := by
  have clean {k u} (get : BIR.Generic.fetch p k = some u) : u.action.floating = false := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp get
    have mem : (k,u) ∈ p := by rw [eq]; exact List.mem_append_right l (.head _)
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp int _ mem
  cases e with
  | canonical v => exact v
  | scalar hit act | lanes hit act =>
    have bad := clean hit
    rw [act] at bad
    contradiction

theorem Pulse.packet (e : Pulse p i j) :
    ∃ s w c m, i = (.run s,w) ∧ dispatch p (.run s,w) = BIR.Generic.Packets.Op.tick c m ∧
      j = (c,{w with memory := m}) := by
  have next := e.2
  obtain ⟨ctl,w⟩ := i
  cases ctl with
  | stop => contradiction
  | run s =>
    rw [advance] at next
    cases eq : (dispatch p (.run s,w) : BIR.Generic.Packets.Op (.run s)) <;>
      rw [eq] at next <;> try contradiction
    cases next
    exact ⟨s,w,_,_,rfl,by assumption,rfl⟩

theorem Pulse.only (e : Pulse p i j) (other : BIR.Generic.Step (dispatch p) i k) : k = j := by
  obtain ⟨s,w,c,m,rfl,eq,rfl⟩ := e.packet
  unfold BIR.Generic.Step at other
  rw [eq] at other
  obtain ⟨_,rfl⟩ := other
  rfl

theorem widen (path : Path (Pulse p) i n j) : Path (Wide p) i n j := by
  induction path with
  | nil => exact .nil
  | more _ e ih => exact .more ih e.1

def Stopped (i : Config) := ∃ s reason w, i = (.stop s reason,w)

theorem observed (seen : Source.sees mode i o) : Stopped i := by
  obtain ⟨c,w⟩ := i
  cases c with
  | run => contradiction
  | stop => exact ⟨_,_,_,rfl⟩

theorem terminal (stop : Stopped i) (e : Pulse p i j) : False := by
  obtain ⟨_,_,_,rfl⟩ := stop
  exact nomatch e.2

theorem completed (path : Path (Pulse p) i n j) (run : Execution p j why) :
    Execution p i why := by
  induction path with
  | nil => exact run
  | more _ e ih =>
    obtain ⟨s,w,c,m,rfl,eq,rfl⟩ := e.packet
    exact ih (.tick eq run)

theorem terminating (run : Execution p i why) : Eventually (must (Pulse p)) Stopped i := by
  induction run with
  | done => exact .done _ ⟨_,_,_,rfl⟩
  | @tick s w c m reason eq _ ih =>
    have e : Pulse p (.run s,w) (c,{w with memory := m}) := by
      refine ⟨.canonical ?_,?_⟩
      · unfold BIR.Generic.Step; rw [eq]; exact ⟨(),rfl⟩
      · rw [advance,eq]; rfl
    refine .step _ (· = _) ⟨⟨_,e⟩,fun _ v => Option.some.inj (v.2.symm.trans e.2)⟩ ?_
    exact fun _ h => h.symm ▸ ih

theorem Verified.settle (v : Verified b h p id a d x) (r : Linked b h id a mode d x s i)
    (stop : Stopped i) : Eventually (must (Step b.image h)) (fun t => t.done = true) s := by
  suffices ∀ n t, Linked b h id a mode d x t i → rank b h d t i < n →
      Eventually (must (Step b.image h)) (fun u => u.done = true) t from
    this _ _ r (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ z => False.elim (Nat.not_lt_zero _ z)
  | succ n ih =>
    intro t rel le
    cases live : t.done with
    | true => exact .done _ live
    | false =>
      obtain ⟨q,k,j,move,path,after,drop⟩ := v.next rel live
      rcases Ground.first path with ⟨rfl,rfl⟩|⟨_,_,bad,_⟩
      · obtain ⟨_,_,file⟩ := v.file
        exact .step t (· = q) ⟨⟨_,move.enabled.1⟩,fun _ => move.only file⟩
          (fun _ eq => eq.symm ▸ ih q after (Nat.lt_of_lt_of_le (drop rfl) (Nat.le_of_lt_succ le)))
      exact False.elim (terminal stop bad)

theorem Verified.terminates (v : Verified b h p id a d x) (r : Linked b h id a mode d x s i)
    (run : Execution p i why) : Eventually (must (Step b.image h)) (fun t => t.done = true) s := by
  refine Ground.transfer (v.link mode) Stopped _ terminal (fun rel => v.settle rel) ?_ r (terminating run)
  intro t j rel _
  cases live : t.done with
  | true => exact .inl rfl
  | false =>
    obtain ⟨_,_,_,move,_⟩ := v.next rel live
    exact .inr ⟨_,move.enabled.1⟩

def Infinite {T : Type} (step : T → T → Prop) (s : T) :=
  ∃ run : Nat → T, run 0 = s ∧ ∀ n, step (run n) (run (n+1))

def iterate {T : Type} (step : T → Option T) (s : T) : Nat → T
  | 0 => s
  | n+1 => let t := iterate step s n; (step t).getD t

theorem atIndex (path : Path (Pulse p) i n j) :
    iterate (advance p) i n = j ∧
    ∀ k, k < n → Wide p (iterate (advance p) i k) (iterate (advance p) i (k+1)) := by
  induction path with
  | nil => exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | @more n a z _ e ih =>
    have next : iterate (advance p) i (n+1) = z := by simp only [iterate,ih.1,e.2,Option.getD_some]
    refine ⟨next,fun k lt => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|lower
    · rw [ih.1,next]; exact e.1
    exact ih.2 k lower

theorem unbounded (l : Ground.Link (Step b.image h) (Pulse p)) (r : l.rel s i)
    (inf : Infinite (Step b.image h) s) (k : Nat) :
    ∃ n j, k ≤ n ∧ Path (Pulse p) i n j := by
  obtain ⟨run,rfl,step⟩ := inf
  have path (u n : Nat) : Path (Step b.image h) (run u) n (run (u+n)) := by
    induction n with
    | zero => exact .nil
    | succ n ih => exact .more ih (step _)
  suffices ∃ u n j, k ≤ n ∧ Path (Pulse p) i n j ∧ l.rel (run u) j by
    obtain ⟨_,_,_,le,w,_⟩ := this
    exact ⟨_,_,le,w⟩
  induction k with
  | zero => exact ⟨0,0,i,Nat.le_refl _,.nil,r⟩
  | succ k ih =>
    obtain ⟨u,n,j,le,w,rel⟩ := ih
    obtain ⟨m,z,more,after⟩ := Ground.progress l rel (path u _)
    exact ⟨_,_,_,Nat.succ_le_succ (Nat.le_trans le (Nat.le_add_right n m)),Ground.join w more,after⟩

theorem continueWide (int : integerCode p) (path : Path (Pulse p) i n j)
    (inf : Infinite (Wide p) i) : Infinite (Wide p) j := by
  induction path with
  | nil => exact inf
  | more _ e ih =>
    obtain ⟨run,rfl,step⟩ := ih
    exact ⟨fun n => run (n+1),e.only (ordinary_step int (step 0)),fun n => step _⟩

theorem Verified.diverges (v : Verified b h p id a d x) (int : integerCode p)
    (r : Linked b h id a mode d x s i) : Infinite (Step b.image h) s ↔ Infinite (Wide p) i := by
  constructor
  · intro inf
    refine ⟨iterate (advance p) i,rfl,fun k => ?_⟩
    obtain ⟨_,_,lt,path⟩ := unbounded (b := b) (v.link mode) r inf (k+1)
    exact (atIndex path).2 k lt
  · intro inf
    let run := iterate (follow b.image h) s
    have go {n j} (rel : Linked b h id a mode d x (run n) j) (forever : Infinite (Wide p) j) :
        Step b.image h (run n) (run (n+1)) ∧
          ∃ k, Linked b h id a mode d x (run (n+1)) k ∧ Infinite (Wide p) k := by
      have live : (run n).done = false := by
        apply Bool.eq_false_iff.mpr
        intro done
        obtain ⟨_,_,_,_,seen⟩ := rel.exit done
        obtain ⟨_,_,_,rfl⟩ := observed seen
        obtain ⟨stream,eq,edge⟩ := forever
        have first := ordinary_step int (edge 0)
        rw [eq] at first
        obtain ⟨ans,_⟩ := first
        exact nomatch ans
      obtain ⟨q,_,_,move,path,after,_⟩ := v.next rel live
      have eq : run (n+1) = q := by
        change (follow b.image h (run n)).getD (run n) = _
        rw [move.followed]; rfl
      rw [eq]
      exact ⟨move.enabled.1,_,after,continueWide int path forever⟩
    have all (n) : ∃ j, Linked b h id a mode d x (run n) j ∧ Infinite (Wide p) j := by
      induction n with
      | zero => exact ⟨i,r,inf⟩
      | succ _ ih => obtain ⟨_,rel,f⟩ := ih; exact (go rel f).2
    refine ⟨run,rfl,fun n => ?_⟩
    obtain ⟨_,rel,f⟩ := all n
    exact (go rel f).1

end Oath.X64.LLVM.Loops
