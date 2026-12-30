import Oath.Wasm.LLVM.Fallback.Control

/- The view, gain and counter occupy locals 0..3. Copy the four
   recurrence lanes into 4..7 simultaneously at each loop boundary.
   The loaded word and all SSA temporaries start at 8. -/
namespace Oath.Wasm.Structural.Complete.Fold
open BIR.Generic (Code World point sliceWord Datum)
open Oath.Wasm.Structural.Float (Map Represents Live slots place indices)
open Linear (Ram Flow Seq Has Context)
open Heap (Atom Known)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

deriving instance DecidableEq for Heap.Atom

structure Constants where
  x : List Atom
  y : List Atom

def gainMap : Map :=
  ⟨3,fun i => if i = .slot 1 then some (.num 32 (.localAt 2)) else none⟩

def insert (d : Map) (i : BIR.Loc) (t : Float.Item) : Map := d.assign i none 0 t
def Constants.base (a : Constants) : Map :=
  let d : Map := {gainMap with top := 8}
  insert (insert (insert (insert d (.slot 2) (.vec .f32 a.x))
    (.slot 3) (.vec .f32 a.y)) (.slot 4) (.vec .f32 (indices 4 4))) (.slot 5) (.num 64 (.localAt 3))

def Constants.loaded (a : Constants) (h : Header) :=
  a.base.assign (.reg h.elem) none 1 (.num 32 (.localAt 8))

def literal : Atom → Bool | .lit _ => true | _ => false
def spare : Atom → Bool | .lit _ => true | .localAt j => 8 ≤ j
def vector (d : Map) (j : Nat) := d.vector ⟨.f32,4⟩ (.slot j)

structure Plan where
  init : Part
  a : Constants
  seed : List Atom
  head : Header
  body : Part
  carry : List Atom
  latch : Latch
  last : Part
  reg : Nat
  output : Atom

def lower (p : Code) (entry : Nat) : Option Plan := do
  let n := p.length+1
  let init ← trace p 2 n ⟨entry,0,0⟩ gainMap
  let a := Constants.mk (← vector init.map 2) (← vector init.map 3)
  let seed ← vector init.map 4
  let h ← parseHead p init.pos
  let body ← trace p 4 n (next (go init.pos h.body) 2) (a.loaded h)
  let carry ← vector body.map 4
  let l ← parseLatch p body.pos
  let last ← trace p 0 n (go init.pos h.exit) a.base
  let .ret r ← read p last.pos | none
  return ⟨init,a,seed,h,body,carry,l,last,r,← last.map.arg 32 r⟩

structure Source (p : Code) (id : Nat) (g : Plan) : Prop where
  init : trace p 2 (p.length+1) ⟨id,0,0⟩ gainMap = some g.init
  body : trace p 4 (p.length+1) (next (go g.init.pos g.head.body) 2) (g.a.loaded g.head) = some g.body
  last : trace p 0 (p.length+1) (go g.init.pos g.head.exit) g.a.base = some g.last
  x : vector g.init.map 2 = some g.a.x
  y : vector g.init.map 3 = some g.a.y
  seed : vector g.init.map 4 = some g.seed
  carry : vector g.body.map 4 = some g.carry
  ret : read p g.last.pos = some (.ret g.reg)
  out : g.last.map.arg 32 g.reg = some g.output

theorem lowered {g : Plan} {id : Nat} (ok : lower p id = some g) : Source p id g := by
  unfold lower at ok
  obtain ⟨_,init,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,x,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,y,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,seed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,carry,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,last,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨op,ret,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases op <;> try contradiction
  obtain ⟨_,out,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨init,body,last,x,y,seed,carry,ret,out⟩

def Plan.valid (g : Plan) (p : Code) :=
  g.head.test p g.init.pos && g.head.access p (go g.init.pos g.head.body) &&
  g.latch.test p g.body.pos g.init.pos &&
  decide (g.init.map.scalar 64 (.slot 5) = some (.lit 0) ∧
    g.body.map.arg 64 g.latch.ix = some (.localAt 3) ∧
    g.body.map.arg 64 g.latch.one = some (.lit 1)) &&
  g.a.x.all literal && g.a.y.all literal && g.seed.all spare && g.carry.all spare

def copies (n : Nat) : List Atom → Seq
  | [] => []
  | x::xs => (x.read ++ [(.localSet n,[.i64])]) ++ copies (n+1) xs

def start : Seq := [(i64 0,[]),(.localSet 3,[.i64])]
def test : Seq := [(.localGet 3,[]),(.localGet 1,[.i64]),(.numeric 0x54,[.i64,.i64])]
def access : Seq :=
  Linear.address (some 0) 3 .full ++ [(Linear.loadOp .full 0,[.i32]),(.localSet 8,[.i64])]
def bump : Seq :=
  [(.localGet 3,[]),(i64 1,[.i64]),(.numeric 0x7c,[.i64,.i64]),(.localSet 3,[.i64])]

variable {c d : Site} {ls ls' : Locals} {r : Ram} {n i j a b gain : Nat}
  {xs : List Atom} {as ys : List Nat} {s u : Src} {t : Float.Item} {v : Datum}
  {g : Plan} {k : Constants} {m : Map}

theorem has_move (h : Has c ls i a) (fn : d.fn = c.fn) : Has d ls i a := by
  rw [Has,Site.get_move fn,Site.ty,fn]; exact h

theorem keep_inputs (keep : Float.Kept c ls n ls' j) (small : a < 2^64) (lt : i < n)
    (h : Has c ls i a) : Has c ls' i a :=
  (keep (x := .localAt i) ⟨small,lt,h⟩).2.2

theorem data_move (h : Float.Data c ls n 32 xs as) (fn : d.fn = c.fn) : Float.Data d ls n 32 xs as := by
  induction h with
  | nil => exact .nil
  | @cons x _ _ _ head _ ih =>
    refine .cons ⟨?_,head.2⟩ ih
    cases x with
    | lit => exact head.1
    | localAt => exact ⟨head.1.1,head.1.2.1,has_move head.1.2.2 fn⟩

theorem data_write (h : Float.Data c ls n 32 xs as) (ok : xs.all spare) (lt : i < 8) :
    Float.Data c (put ls i (raw a)) n 32 xs as := by
  induction h with
  | nil => exact .nil
  | @cons x z _ _ head _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .cons ⟨⟨head.1.1,?_⟩,head.2⟩ (ih rest)
    cases x with
    | lit => exact head.1.2
    | localAt j =>
      have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (of_decide_eq_true one : 8 ≤ j))
      exact ⟨head.1.2.1,head.1.2.2.1,(read_other ne).trans head.1.2.2.2⟩

theorem copy_flow (h : Float.Data c ls n 32 xs as) (ok : xs.all spare) (fit : i+as.length ≤ 8)
    (ty : slots c i as.length) :
    Flow c r ls [] (copies i xs) r (place ls i as) [] := by
  induction xs generalizing as ls i with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with | cons head more =>
    obtain ⟨_,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨slot,tail⟩ := Bool.and_eq_true_iff.mp ty
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at fit
    have lt := Nat.le_trans (Nat.le_add_right ..) fit
    exact (head.1.read.seq (.set (of_decide_eq_true slot))).seq
      (ih (data_write more rest lt) rest fit tail)

def Const (xs : List Atom) (s : Src) (j : Nat) :=
  ∃ vs, s.frame.get (.slot j) = some (.lanes .f32 vs) ∧ ∀ c ls, Float.Data c ls 8 32 xs vs

theorem constant (h : Float.Data c ls n 32 xs as) (ok : xs.all literal) :
    ∀ d l, Float.Data d l 8 32 xs as := by
  intro d l
  induction h with
  | nil => exact .nil
  | @cons x _ _ _ head _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases x with
    | localAt => contradiction
    | lit => exact .cons head (ih rest)

structure Fixed (k : Constants) (s : Src) (ys : List Nat) (gain : Nat) : Prop where
  view : ViewAt s ys
  arg : s.frame.get (.slot 1) = some (.word gain)
  x : Const k.x s 2
  y : Const k.y s 3

theorem Fixed.keep (h : Fixed k s ys gain) (ok : Stable n s u) (le : 4 ≤ n) : Fixed k u ys gain := by
  obtain ⟨v,a,⟨x,b,c⟩,⟨y,d,e⟩⟩ := h
  exact ⟨(ok 0 (Nat.lt_of_lt_of_le (by decide) le)).trans v,
    (ok 1 (Nat.lt_of_lt_of_le (by decide) le)).trans a,
    ⟨x,(ok 2 (Nat.lt_of_lt_of_le (by decide) le)).trans b,c⟩,
    ⟨y,(ok 3 (Nat.lt_of_lt_of_le (by decide) le)).trans d,e⟩⟩

structure Invariant (k : Constants) (s : Src) (c : Site) (ls : Locals)
    (b : Nat) (ys : List Nat) (gain i : Nat) : Prop where
  fixed : Fixed k s ys gain
  index : Index s i
  ptr : Has c ls 0 b
  size : Has c ls 1 ys.length
  arg : Has c ls 2 gain
  ix : Has c ls 3 i
  lanes : ∃ as, s.frame.get (.slot 4) = some (.lanes .f32 as) ∧ Float.Data c ls 8 32 (indices 4 4) as

theorem live_insert {j : BIR.Loc} (h : Live m c ls s.frame.get) (get : s.frame.get j = some v)
    (rep : Represents c ls m.top t v) : Live (insert m j t) c ls s.frame.get := by
  intro i x read
  simp only [insert,Float.Map.assign,reduceCtorEq,ite_false] at read
  split at read
  · next eq => cases read; exact ⟨v,eq ▸ get,rep⟩
  · exact h _ _ read

theorem gain_live {n : Nat} (lt : 2 < n) (arg : s.frame.get (.slot 1) = some (.word gain))
    (small : gain < 2^32) (v : Has c ls 2 gain) :
    Live {gainMap with top := n} c ls s.frame.get := by
  intro i x read
  simp only [gainMap] at read
  split at read
  · next eq => cases read; exact ⟨_,eq ▸ arg,gain,rfl,⟨Linear.widen32 (Nat.le_of_lt small),lt,v⟩,small⟩
  · contradiction

theorem Invariant.live (h : Invariant k s c ls b ys gain i) (stable : Stable 6 s u)
    (fn : d.fn = c.fn) (small : gain < 2^32) (lt : i < 2^64) :
    Live k.base d ls u.frame.get := by
  obtain ⟨_,arg,⟨x,xget,xs⟩,⟨y,yget,ys⟩⟩ := h.fixed.keep stable (by decide)
  obtain ⟨as,get,data⟩ := h.lanes
  have f := gain_live (by decide : 2 < 8) arg small (has_move h.arg fn)
  have a := live_insert (t := .vec .f32 k.x) f xget ⟨x,rfl,xs _ _⟩
  have b := live_insert (t := .vec .f32 k.y) a yget ⟨y,rfl,ys _ _⟩
  have v := live_insert (t := .vec .f32 (indices 4 4)) b ((stable 4 (by decide)).trans get)
    ⟨as,rfl,data_move data fn⟩
  exact live_insert v ((stable 5 (by decide)).trans h.index)
    ⟨i,rfl,⟨lt,show 3 < 8 by decide,has_move h.ix fn⟩,lt⟩

theorem loaded_live {h : Header} (live : Live k.base c ls s.frame.get)
    (get : s.frame.get (.reg h.elem) = some (.word a)) (small : a < 2^32)
    (ty : c.ty 8 = some .i64) :
    Live (k.loaded h) c (put ls 8 (raw a)) s.frame.get := by
  intro j x hit
  simp only [Constants.loaded,Float.Map.assign,reduceCtorEq,ite_false] at hit
  split at hit
  · next eq => cases hit; exact ⟨_,eq ▸ get,a,rfl,Heap.fresh ty (Linear.widen32 (Nat.le_of_lt small)),small⟩
  · obtain ⟨v,read,rep⟩ := live _ _ hit
    exact ⟨v,read,rep.keep (fun h => h.bump a)⟩

theorem restore (fixed : Fixed k s ys gain) (idx : Index s i)
    (ptr : Has c ls 0 b) (size : Has c ls 1 ys.length) (arg : Has c ls 2 gain)
    (get : s.frame.get (.slot 4) = some (.lanes .f32 as))
    (len : as.length = 4) (small : ∀ a ∈ as, a < 2^32)
    (ty : slots c 3 5) :
    Invariant k s c (place (put ls 3 (raw i)) 4 as) b ys gain i := by
  obtain ⟨ix,types⟩ := Bool.and_eq_true_iff.mp ty
  have four : slots c 4 as.length := len.symm ▸ types
  have held {j a} (le : j < 4) (h : Has c (put ls 3 (raw i)) j a) :
      Has c (place (put ls 3 (raw i)) 4 as) j a := by
    suffices ∀ l n, j < n → Has c l j a → Has c (place l n as) j a from this _ _ le h
    clear four small len get
    induction as with
    | nil => exact fun _ _ _ x => x
    | cons z zs ih =>
      intro l n lt h
      exact ih _ _ (Nat.lt_succ_of_lt lt) ⟨h.1,(read_other (Nat.ne_of_lt lt)).trans h.2⟩
  have lanes := Float.placed (ls := put ls 3 (raw i)) four (by decide : 32 ≤ 64) small
  rw [len] at lanes
  exact ⟨fixed,idx,held (by decide) ⟨ptr.1,(read_other (by decide)).trans ptr.2⟩,
    held (by decide) ⟨size.1,(read_other (by decide)).trans size.2⟩,
    held (by decide) ⟨arg.1,(read_other (by decide)).trans arg.2⟩,
    held (by decide) ⟨of_decide_eq_true ix,read_after (of_decide_eq_true ix)⟩,as,get,lanes⟩

end Oath.Wasm.Structural.Complete.Fold
