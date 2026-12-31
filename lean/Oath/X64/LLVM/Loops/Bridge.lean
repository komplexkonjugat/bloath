import Oath.X64.LLVM.Loops.Travel

/- The same check applies at entry and at every back edge. The two
   segments need not have equal lengths, matching branch order, or
   equal intermediate PCs. Neither is allowed to be empty. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.BIR.Generic (Code Config Wide Values)
open Oath.X64.LLVM.Target (File Image)
open Replay (Host)
open Oath.Ground (Path)
set_option backward.match.sparseCases false

structure Point where
  store : Store
  facts : Facts
  fresh : Nat
  file : File
  base : Option Int
  probed : Int

structure Loop where
  body : Point
  slots : List (Nat × BIR.Loc)
  lo : Int
  fuel : Nat

def Loop.pc (d : Loop) := d.body.file.pc
def Loop.bind (d : Loop) (s : Store) : Sub := fun i => (d.slots.lookup i).bind s.get
def Point.cursor (x : Point) : Cursor := ⟨x.facts,[],x.fresh,x.store⟩
def Point.start (x : Point) (r : Row) : Frame := ⟨blank x.file,x.base,r.events,none,x.probed⟩
def context (lo : Int) (r : Row) : Context := ⟨r.facts,lo,match r.next with | .stop _ => true | _ => false⟩
def canonical : Answer → Answer
  | .value x => .value (norm x)
  | .fault k => .fault k

theorem canonical_ok (x : Answer) (ρ : Inputs) : (canonical x).eval ρ = x.eval ρ := by
  cases x <;> simp only [canonical,Answer.eval,norm_eval]

def matchesEnd (d : Loop) (fs : Facts) : Node Store → Node Frame → Bool
  | .stop x,.stop y => decide (canonical x = canonical y)
  | .run s,.run f =>
    let θ := d.bind s
    !f.probe && f.events.isEmpty && decide (f.base = d.body.base ∧ f.probed = d.body.probed) &&
      agrees θ s d.body.store && establishes fs θ d.body.facts && fileFit θ f.file d.body.file
  | _,_ => false

def leg (e : Image) (a : ABI) (d : Loop) (x : Point) (r : Row) :=
  travel e a (context d.lo r) d.pc d.fuel (x.start r)

def accepts (p : Code) (id : Nat) (e : Image) (a : ABI) (d : Loop) (x : Point) :=
  fileFree x.fresh (blank x.file) &&
  (segment p id d.body.store.block p.length x.cursor).any fun rs =>
    rs.all fun r => (leg e a d x r).any (matchesEnd d r.facts r.next)

def Aligned (b : World) (id : Nat) (mode : BIR.Mode) (lo : Int) (x : Point)
    (s : Replay.State) (i : Config) :=
  s.done = false ∧ Safe b lo s.cpu.core.mem ∧
  ∃ ρ u t, i = source id mode x.store u ∧ Models ρ t u x.store ∧ TrueAt x.facts ρ ∧
    Resident b lo s.cpu.core.mem x.base t ∧ Rel (withArgs b ρ) s.saved s.serial (blank x.file) s.cpu

def Exit (b : World) (h : Host) (a : ABI) (mode : BIR.Mode) (lo : Int) (s : Replay.State) (i : Config) :=
  s.done = true ∧ Framed b lo s ∧ ∃ o, Returned b h a s.cpu o ∧ Source.sees mode i o

def Endpoint (b : World) (h : Host) (id : Nat) (a : ABI) (mode : BIR.Mode) (d : Loop)
    (i : Config) (s : Replay.State) (z : Int) :=
  (Aligned b id mode d.lo d.body s i ∧ z = d.body.probed) ∨ Exit b h a mode d.lo s i

variable {b : World} {h : Host} {a : ABI} {s q : Replay.State} {t : Heap} {id : Nat}
  {p : Code} {i j : Config} {mode : BIR.Mode} {d : Loop} {x : Point} {r : Row}

theorem matchedEnd (v : Represents id mode ρ t i r.next) (env : TrueAt r.facts ρ)
    (ok : matchesEnd d r.facts r.next u) (out : Result (withArgs b ρ) h a (context d.lo r) t s u)
    (mark : ∀ f, u = .run f → z = f.probed) : Endpoint b h id a mode d i s z := by
  unfold context at out
  cases eq : r.next <;> rw [eq] at v ok out <;> cases u <;> try contradiction
  case stop.stop y z =>
    obtain ⟨done,safe,returned⟩ := out
    have same : y.eval ρ = z.eval ρ := (canonical_ok y ρ).symm.trans
      ((congrArg (Answer.eval ρ) (of_decide_eq_true ok)).trans (canonical_ok z ρ))
    change Source.sees mode i (y.eval ρ) at v
    rw [same] at v
    exact .inr ⟨done,safe.caller,z.eval ρ,⟨returned.abi,returned.depth,returned.outcome⟩,v⟩
  case run.run src f =>
    obtain ⟨u,rfl,models⟩ := v
    obtain ⟨live,rel,safe,pending,_⟩ := out
    simp only [matchesEnd,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at ok
    obtain ⟨⟨⟨⟨⟨_,empty⟩,base,probe⟩,same⟩,facts⟩,file⟩ := ok
    obtain ⟨spot,words⟩ := agrees_ok (id := id) models same mode
    rw [empty,base] at pending
    rcases pending with ⟨bad,_⟩|⟨a,heap,tr⟩
    · contradiction
    cases tr
    exact .inl ⟨⟨live,safe_args safe b.arg,_,_,_,spot,words,established env facts,
      resident_args heap b.arg,file_ok rel file⟩,(mark f rfl).trans probe⟩

def Waiting (b : World) (h : Host) (id : Nat) (a : ABI) (mode : BIR.Mode) (d : Loop)
    (s : Replay.State) (i : Config) (z : Int) :=
  ∃ n, n < d.fuel ∧ Journey b h d.lo d.pc (Endpoint b h id a mode d i) s z n

theorem accepts_ok (file : Target.read elf name = some b.image) (host : BoundHost b h)
    (ok : accepts p id b.image a d x) (v : Aligned b id mode d.lo x s i) :
    ∃ q n j z, Next b.image h s q ∧ ProbeEdge b.sp b.image d.lo s q x.probed z ∧
      Path (Pulse p) i (n+1) j ∧ Waiting b h id a mode d q j z := by
  obtain ⟨live,safe,ρ,u,start,rfl,models,facts,heap,rel⟩ := v
  obtain ⟨uses,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rs,src,all⟩ := any_some rest
  obtain ⟨r,mem,σ,n,j,same,path,endAt⟩ := segment_ok src facts (.nil (h := start)) models mode
  obtain ⟨t,env,tr,last⟩ := endAt
  obtain ⟨node,run,matchEnd⟩ := any_some (List.all_eq_true.mp all _ mem)
  have ready : HoldsAt (withArgs b σ) (context d.lo r) s.saved s.serial t (x.start r) s.cpu :=
    ⟨fresh_file (b := withArgs b ρ) same rel uses,safe_args safe σ,
      .inr ⟨_,resident_args heap σ,tr⟩,noFlag _ _⟩
  obtain ⟨q,k,z,step,edge,lt,trip⟩ := travel_ok (b := withArgs b σ) (s := s) file host env live ready run
  exact ⟨q,n,j,z,step,edge,path,k,lt,trip.map
    (fun _ _ result => matchedEnd last env matchEnd result.1 result.2)⟩

def AtMark (b : World) (h : Host) (id : Nat) (a : ABI) (mode : BIR.Mode) (d : Loop) (x : Point)
    (s : Replay.State) (i : Config) (z : Int) :=
  (Aligned b id mode d.lo x s i ∧ z = x.probed) ∨ Waiting b h id a mode d s i z

def Linked (b : World) (h : Host) (id : Nat) (a : ABI) (mode : BIR.Mode) (d : Loop) (x : Point)
    (s : Replay.State) (i : Config) :=
  ∃ z, AtMark b h id a mode d x s i z

def rank (b : World) (h : Host) (d : Loop) (s : Replay.State) (_ : Config) :=
  distance b.image h d.pc d.fuel s

structure Verified (b : World) (h : Host) (p : Code) (id : Nat) (a : ABI) (d : Loop) (x : Point) : Prop where
  file : ∃ elf name, Target.read elf name = some b.image
  host : BoundHost b h
  entry : accepts p id b.image a d x
  body : accepts p id b.image a d d.body

theorem Verified.nextAt (v : Verified b h p id a d x) (rel : AtMark b h id a mode d x s i u)
    (live : s.done = false) :
    ∃ q n j z, Next b.image h s q ∧ ProbeEdge b.sp b.image d.lo s q u z ∧
      Path (Pulse p) i n j ∧ AtMark b h id a mode d x q j z ∧
      (n = 0 → rank b h d q j < rank b h d s i) := by
  obtain ⟨_,_,file⟩ := v.file
  have beginAt {y} (ok : accepts p id b.image a d y) (r : Aligned b id mode d.lo y s i ∧ u = y.probed) :
      ∃ q n j z, Next b.image h s q ∧ ProbeEdge b.sp b.image d.lo s q u z ∧
        Path (Pulse p) i n j ∧ AtMark b h id a mode d x q j z ∧
        (n = 0 → rank b h d q j < rank b h d s i) := by
    obtain ⟨q,n,j,z,step,edge,path,after⟩ := accepts_ok file v.host ok r.1
    exact ⟨_,_,_,z,step,r.2.symm ▸ edge,path,.inr after,fun h => nomatch h⟩
  rcases rel with r|⟨n,lt,trip⟩
  · exact beginAt v.entry r
  have before := trip.distance_eq (Nat.le_of_lt lt)
  cases trip with
  | endAt _ endAt =>
    rcases endAt with r|r
    · exact beginAt v.body r
    · exact False.elim (Bool.false_ne_true (live.symm.trans r.1))
  | more _ _ step edge tail =>
    have small := Nat.lt_of_succ_lt lt
    exact ⟨_,0,i,_,step,edge,.nil,.inr ⟨_,small,tail⟩,fun _ => by
      rw [rank,rank,before,tail.distance_eq (Nat.le_of_lt small)]; exact Nat.lt_succ_self _⟩

theorem Verified.next (v : Verified b h p id a d x) (rel : Linked b h id a mode d x s i)
    (live : s.done = false) :
    ∃ q n j, Next b.image h s q ∧ Path (Pulse p) i n j ∧ Linked b h id a mode d x q j ∧
      (n = 0 → rank b h d q j < rank b h d s i) := by
  obtain ⟨_,atMark⟩ := rel
  obtain ⟨q,n,j,z,step,_,path,after,drop⟩ := v.nextAt atMark live
  exact ⟨q,n,j,step,path,⟨z,after⟩,drop⟩

def ProbedStep (top : Nat) (e : Image) (h : Host) (lo : Int) (s q : Replay.State × Int) :=
  Step e h s.1 q.1 ∧ ProbeEdge top e lo s.1 q.1 s.2 q.2

-- Lift any architectural prefix to a same-length trace of actual stores.
-- Include the next edge so a prefix ending exactly one page below the
-- last touch already imposes the obligation on every possible successor.
theorem Verified.probes (v : Verified b h p id a d x) (start : AtMark b h id a mode d x s i 0)
    (path : Path (Step b.image h) s n q) :
    ∃ z, Path (ProbedStep b.sp b.image h d.lo) (s,0) n (q,z) ∧
      ∀ t, Step b.image h q t → ∃ w, ProbeEdge b.sp b.image d.lo q t z w := by
  obtain ⟨_,_,file⟩ := v.file
  have trace : ∃ z j, Path (ProbedStep b.sp b.image h d.lo) (s,0) n (q,z) ∧
      AtMark b h id a mode d x q j z := by
    induction path with
    | nil => exact ⟨0,i,.nil,start⟩
    | more _ move ih =>
      obtain ⟨_,_,prior,rel⟩ := ih
      obtain ⟨_,_,j,z,step,edge,_,after,_⟩ := v.nextAt rel move.1
      cases step.only file move
      exact ⟨z,j,.more prior ⟨move,edge⟩,after⟩
  obtain ⟨z,_,prefixes,rel⟩ := trace
  refine ⟨z,prefixes,?_⟩
  intro t move
  obtain ⟨_,_,_,w,step,edge,_⟩ := v.nextAt rel move.1
  cases step.only file move
  exact ⟨w,edge⟩

def Verified.link (v : Verified b h p id a d x) (mode : BIR.Mode) :
    Ground.Link (Step b.image h) (Pulse p) where
  rel := Linked b h id a mode d x
  rank := rank b h d
  next := by
    intro s q i rel edge
    obtain ⟨_,_,file⟩ := v.file
    obtain ⟨z,n,j,step,path,r,drop⟩ := v.next rel edge.1
    cases step.only file edge
    exact ⟨n,j,path,r,drop⟩

theorem Linked.framed (rel : Linked b h id a mode d x s i) : Framed b d.lo s := by
  rcases rel with ⟨_,⟨r,_⟩|⟨_,_,trip⟩⟩
  · exact r.2.1.caller
  cases trip with
  | endAt _ last => exact last.elim (fun r => r.1.2.1.caller) (fun r => r.2.1)
  | more _ frame => exact frame

theorem Linked.exit (rel : Linked b h id a mode d x s i) (done : s.done = true) :
    Exit b h a mode d.lo s i := by
  rcases rel with ⟨_,⟨r,_⟩|⟨_,_,trip⟩⟩
  · exact False.elim (Bool.false_ne_true (r.1.symm.trans done))
  cases trip with
  | endAt _ last =>
    exact last.resolve_left (fun r => Bool.false_ne_true (r.1.1.symm.trans done))
  | more _ _ step => exact False.elim (Bool.false_ne_true (step.1.symm.trans done))

end Oath.X64.LLVM.Loops
