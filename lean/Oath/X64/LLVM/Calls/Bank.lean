import Oath.X64.LLVM.Calls.Image

/- Fresh names are disjoint from all earlier inputs, spills, saved
   continuations, facts and lanes. Extending an interpretation never
   changes an observation that can be used by a following instruction. -/
namespace Oath.X64.LLVM.Calls
open Oath.BIR.Generic (FP)
open Arch
open Loops (Same free withArgs Safe)
open Oath.X64.LLVM.Target (File Image)
set_option backward.match.sparseCases false

structure View where
  reg : GP
  width : Nat
  count : Nat
  get : Nat → Expr

def View.Valid (ρ : Inputs) (m : Machine) (v : View) := ∀ i, i < v.count →
  laneBits v.width (m.vec v.reg).bits i = (v.get i).eval ρ

def View.freeAt (k : Nat) (v : View) := (List.range v.count).all fun i => free k (v.get i)

structure Compare where
  format : FP
  x : Expr
  y : Expr

def Compared (ρ : Inputs) (m : Machine) (g : Option Compare) :=
  ∀ c, g = some c → m.core.flags = SSE.compareFlags c.format (c.x.eval ρ) (c.y.eval ρ)

structure Bank where
  file : File
  fresh : Nat
  log : Log := {}
  views : List View := []
  cmp : Option Compare := none

structure Valid (b : World) (j : Option Continuation) (q : Bank) (m : Machine) : Prop where
  rel : Rel b j 0 q.file m
  safe : Safe b (-4096) m.core.mem
  env : q.log.Valid b.arg
  views : ∀ v ∈ q.views, v.Valid b.arg m
  cmp : Compared b.arg m q.cmp

variable {b : World} {j : Option Continuation} {q : Bank} {m : Machine}

def Bank.atPC (q : Bank) (pc : Nat) := {q with file := {q.file with pc}}

theorem Valid.atPC (v : Valid b j q m) (pc : Nat) : Valid b j (q.atPC pc) (advance m pc) :=
  ⟨v.rel.atPC pc,v.safe,v.env,v.views,v.cmp⟩

def Bank.forget (q : Bank) (f : File) := {q with file := f,views := [],cmp := none}
theorem Valid.forget (v : Valid b j q m) (r : Rel b j' 0 f u) (safe : Safe b (-4096) u.core.mem) :
    Valid b j' (q.forget f) u :=
  ⟨r,safe,v.env,(fun _ e => nomatch e),fun _ e => nomatch e⟩

def Bank.view (q : Bank) (reg : GP) (w n : Nat) :=
  q.views.find? fun v => decide (v.reg = reg ∧ v.width = w ∧ n ≤ v.count)

theorem Valid.view (v : Valid b j q m) (hit : q.view reg w n = some a) (lt : i < n) :
    laneBits w (m.vec reg).bits i = (a.get i).eval b.arg := by
  have ok := List.find?_some hit
  obtain ⟨rfl,rfl,le⟩ := of_decide_eq_true ok
  exact v.views a (List.mem_of_find?_eq_some hit) i (Nat.lt_of_lt_of_le lt le)

def Bank.put (q : Bank) (r : GP) (w n : Nat) (xs : Nat → Expr) : Bank :=
  {q with
    file := q.file.setLane r w (xs 0),cmp := none,
    views := ⟨r,w,n,xs⟩ :: q.views.filter fun a => decide (a.reg ≠ r)}

theorem lowLane (y : Ymm) (small : w ≤ 128) :
    laneBits w y.bits 0 = y.low.val % 2^w := by
  rw [laneBits,Nat.mul_zero,Nat.pow_zero,Nat.div_one,← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 small),
    Ymm.bits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y.low.isLt]

theorem Valid.raise (v : Valid b j q m) (status : Nat) : Valid b j q (m.raise status) :=
  {v with rel := {v.rel with mx := (MXCSR.controls ..).trans v.rel.mx}}

theorem Valid.put (v : Valid b j q m) (r : GP) (vex : Bool) (bits val : Nat)
    {xs : Nat → Expr} (small : w ≤ 128) (pos : 0 < n)
    (lane : ∀ i, i < n → laneBits w ((m.vec r).write vex bits val).bits i = (xs i).eval b.arg) :
    Valid b j (q.put r w n xs) (m.put r vex bits val) := by
  refine ⟨v.rel.lane r vex bits val ?_,v.safe,v.env,?_,fun _ e => nomatch e⟩
  · rw [Machine.put_same,← lowLane _ small]; exact lane 0 pos
  intro a ha i hi
  rcases List.mem_cons.mp ha with rfl|old
  · simp only [Machine.put_same]
    exact lane i hi
  · obtain ⟨mem,ne⟩ := List.mem_filter.mp old
    rw [Machine.put_other _ (Ne.symm (of_decide_eq_true ne))]
    exact v.views _ mem i hi

def Bank.ready (q : Bank) :=
  Loops.fileFree q.fresh q.file && q.views.all (View.freeAt q.fresh) && q.log.freeAt q.fresh

def Bank.blank (q : Bank) := {q with file := {q.file with flags := .unknown},cmp := none}

theorem Valid.fresh (v : Valid b j q m) (ready : q.ready) (e : Same q.fresh b.arg σ) :
    Valid (withArgs b σ) j q.blank m := by
  obtain ⟨left,log⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨file,views⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨left,jump⟩ := Bool.and_eq_true_iff.mp file
  obtain ⟨banks,cells⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨gp,vec⟩ := Bool.and_eq_true_iff.mp banks
  have r := v.rel
  refine ⟨⟨Loops.layout_args r.layout _,r.pc,Loops.fresh_bank e r.gp gp,
    fun i => Loops.fresh_value e (r.vec i) (List.all_eq_true.mp vec _ (List.mem_finRange i)),
    unknown _ _,r.mx,⟨r.mem.text,r.mem.ret,r.mem.got,r.mem.writable,?_⟩,?_,r.serial⟩,
    Loops.safe_args v.safe _,Log.fresh v.env e log,?_,fun _ h => nomatch h⟩
  · intro a mem
    obtain ⟨alloc,x,read,den,lt⟩ := r.mem.cells a mem
    exact ⟨alloc,x,read,Loops.fresh_value e den (List.all_eq_true.mp cells _ mem),lt⟩
  · intro u hu
    change q.file.jump = some u at hu
    obtain ⟨k,eq,pc,buf,pos,fixed,valid⟩ := r.jump u hu
    rw [hu] at jump
    exact ⟨k,eq,pc,buf,pos,fixed,Loops.fresh_bank (g := Loops.savedBank u) e valid jump⟩
  · intro a mem i hi
    exact (v.views a mem i hi).trans (e.expr
      (List.all_eq_true.mp (List.all_eq_true.mp views _ mem) i (List.mem_range.mpr hi)))

def bindWords (ρ : Inputs) (k : Nat) (xs : Nat → Nat) : Inputs :=
  {ρ with word := fun i => if i < k then ρ.word i else xs (i-k)}

theorem oldWords (ρ k xs) : Same k ρ (bindWords ρ k xs) :=
  ⟨rfl,fun _ h => (ite_eq_left h).symm⟩

def names (k w i : Nat) := Expr.arg (k+i) w
theorem newWord (ρ k xs) (lt : xs i < 2^w) :
    (names k w i).eval (bindWords ρ k xs) = xs i := by
  rw [names,Expr.eval,bindWords]
  simp only [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),Nat.add_sub_cancel_left,
    Nat.mod_eq_of_lt lt]

structure Batch where
  op : Nat → Operation
  format : FP
  width : Nat
  count : Nat
  left : Nat → Expr
  right : Nat → Expr

def Batch.record (r : Batch) (k i : Nat) : Record :=
  ⟨r.op i,r.format,r.left i,r.right i,names k r.width i⟩
def Batch.ready (r : Batch) (k : Nat) :=
  (List.range r.count).all fun i => free k (r.left i) && free k (r.right i)
def Bank.emit (q : Bank) (r : Batch) : Bank :=
  {q.blank with
    fresh := q.fresh+r.count,
    log := {q.log with rows := (List.range r.count).map (r.record q.fresh) ++ q.log.rows}}

def Batch.Good (r : Batch) (ρ : Inputs) (xs : Nat → Nat) :=
  ∀ i, i < r.count → xs i < 2^r.width ∧
    (r.op i).means r.format ((r.left i).eval ρ) ((r.right i).eval ρ) (xs i)

theorem Valid.emit {r : Batch} (v : Valid b j q m) (ready : q.ready) (inputs : r.ready q.fresh)
    (good : r.Good b.arg xs) :
    Valid (withArgs b (bindWords b.arg q.fresh xs)) j (q.emit r) m := by
  have e := oldWords b.arg q.fresh xs
  have u := v.fresh ready e
  refine {u with env := ⟨u.env.1,?_⟩}
  intro a mem
  rcases List.mem_append.mp mem with new|old
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp new
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inputs _ hi)
    obtain ⟨lt,den⟩ := good i (List.mem_range.mp hi)
    simp only [Record.valid,Batch.record,withArgs,← e.expr x,← e.expr y,newWord _ _ _ lt]
    exact den
  · exact u.env.2 _ old

def single (op : Operation) (f : FP) (width : Nat) (x y : Expr) : Batch :=
  ⟨fun _ => op,f,width,1,fun _ => x,fun _ => y⟩

def Accepts (e : Image) (q : Bank) (action : Machine → Effect Plan) (r : Bank) :=
  q.fresh ≤ r.fresh ∧ ∀ {b j m}, b.image = e → Loaded b → Valid b j q m →
    ∃ p, action m = .ok p ∧ ∀ t, p.Next t →
      ∃ σ, Same q.fresh b.arg σ ∧ Valid (withArgs b σ) j r t

abbrev Transition (e : Image) (q : Bank) (action : Machine → Effect Plan) :=
  {r : Bank // Accepts e q action r}

def exactOp (e : Image) (q : Bank) (action : Machine → Effect Plan) (r : Bank)
    (same : q.fresh = r.fresh)
    (step : ∀ {b j m}, b.image = e → Loaded b → Valid b j q m →
      ∃ t, action m = .ok (.exact t) ∧ Valid b j r t) : Transition e q action :=
  ⟨r,Nat.le_of_eq same,by
    intro b j m image loaded v
    obtain ⟨t,run,ok⟩ := step image loaded v
    refine ⟨_,run,?_⟩
    rintro u (eq : u = t)
    subst u
    exact ⟨b.arg,⟨rfl,fun _ _ => rfl⟩,ok⟩⟩

end Oath.X64.LLVM.Calls
