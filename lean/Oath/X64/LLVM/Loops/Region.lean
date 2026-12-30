import Oath.X64.LLVM.Loops.Branches

/- The two interpreters communicate by an ordered stream of accesses.
   The store is functional. In particular a read in a later iteration
   refers to the current contents, even if the two indices alias. -/
namespace Oath.X64.LLVM.Loops
open Oath.BIR (Loc storeByte)
open Oath.BIR.Generic
set_option backward.match.sparseCases false

inductive Area
  | empty
  | array (n : Nat)
  | slice (p n : Expr)
  deriving DecidableEq

def Area.size : Area → Expr
  | .empty => .lit 0
  | .array n => .lit n
  | .slice _ n => n

def Area.width : Area → Nat
  | .empty => 0
  | .array _ => 8
  | .slice .. => 32

def Area.shape : Area → Shape
  | .empty => ⟨0,.owned 0⟩
  | .array n => ⟨8,.owned n⟩
  | .slice .. => ⟨32,.slice none⟩

inductive Heap
  | empty
  | array (n : Nat) (a : Nat → Nat)
  | slice (p : Nat) (xs : List Nat)

def Heap.read : Heap → Nat → Nat
  | .empty => fun _ => 0
  | .array _ a => a
  | .slice _ xs => sliceWord xs

def Heap.datum : Heap → Datum
  | .empty => .word 0
  | .array n a => .owned 8 n a
  | .slice _ xs => .slice 32 xs

inductive Region (ρ : Inputs) : Area → Heap → Prop
  | empty : Region ρ .empty .empty
  | array : n < 2^64 → (∀ i, i < n → a i < 2^8) → Region ρ (.array n) (.array n a)
  | slice : p.eval ρ = base → n.eval ρ = xs.length → xs.length < 2^64 →
      (∀ i, i < xs.length → sliceWord xs i < 2^32) → Region ρ (.slice p n) (.slice base xs)

inductive Event
  | fill (size : Nat) (byte : Expr)
  | read (a : Area) (index value : Expr)
  | write (n : Nat) (index value : Expr)

inductive Touch (ρ : Inputs) : Heap → Event → Heap → Prop
  | fill : n < 2^64 → v.eval ρ < 2^8 →
      Touch ρ .empty (.fill n v) (.array n (fun _ => v.eval ρ))
  | read : Region ρ a h → i.eval ρ < a.size.eval ρ → v.eval ρ = h.read (i.eval ρ) →
      Touch ρ h (.read a i v) h
  | write : i.eval ρ < n → v.eval ρ < 2^8 → Touch ρ (.array n a) (.write n i v)
      (.array n (storeByte a (i.eval ρ) (v.eval ρ)))

inductive Trace (ρ : Inputs) : Heap → List Event → Heap → Prop
  | nil : Trace ρ h [] h
  | cons : Touch ρ h x r → Trace ρ r xs t → Trace ρ h (x::xs) t

theorem Trace.append (p : Trace ρ h xs r) (q : Touch ρ r e t) : Trace ρ h (xs++[e]) t := by
  induction p with
  | nil => exact .cons q .nil
  | cons a _ ih => exact .cons a (ih q)

def free (k : Nat) : Expr → Bool
  | .arg i _ => decide (i < k)
  | .cut _ a => free k a
  | .put _ _ a b | .bin _ _ a b | .fp _ _ _ a b => free k a && free k b
  | .lit _ => true

def Same (k : Nat) (ρ σ : Inputs) := ρ.reply = σ.reply ∧ ∀ i, i < k → ρ.word i = σ.word i

theorem Same.expr (e : Same k ρ σ) (ok : free k x) : x.eval ρ = x.eval σ := by
  induction x with
  | lit => rfl
  | arg => exact congrArg (· % _) (e.2 _ (of_decide_eq_true ok))
  | cut _ _ ih => exact congrArg (· % _) (ih ok)
  | put _ _ _ _ ih jh | bin _ _ _ _ ih jh | fp _ _ _ _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [Expr.eval,Expr.eval,ih a,jh b]
    try rw [e.1]

def Fact.freeAt (k : Nat) : Fact → Bool
  | .test x _ => free k x
  | .eq x y _ | .lt x y | .le x y | .extent x y => free k x && free k y

theorem Same.facts (e : Same k ρ σ) (ok : fs.all (Fact.freeAt k)) (valid : TrueAt fs ρ) :
    TrueAt fs σ := by
  intro f hf
  have hit := List.all_eq_true.mp ok _ hf
  specialize valid f hf
  cases f <;> simp only [Fact.freeAt,Bool.and_eq_true] at hit
  · rw [Fact.trueAt,← e.expr hit]; exact valid
  all_goals rw [Fact.trueAt,← e.expr hit.1,← e.expr hit.2]; exact valid

def Area.freeAt (k : Nat) : Area → Bool
  | .slice x y => free k x && free k y
  | _ => true

def Event.freeAt (k : Nat) : Event → Bool
  | .fill _ x => free k x
  | .read a i v => a.freeAt k && free k i && free k v
  | .write _ i v => free k i && free k v

theorem Same.region (e : Same k ρ σ) (ok : a.freeAt k) (v : Region ρ a h) : Region σ a h := by
  cases v with
  | empty => exact .empty
  | array bound words => exact .array bound words
  | slice ptr len bound words =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact .slice ((e.expr x).symm.trans ptr) ((e.expr y).symm.trans len) bound words

theorem Same.trace (e : Same k ρ σ) (ok : es.all (Event.freeAt k)) (v : Trace ρ h es r) :
    Trace σ h es r := by
  induction v with
  | nil => exact .nil
  | cons step _ ih =>
    rw [List.all_cons] at ok
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .cons ?_ (ih rest)
    cases step with
    | fill lt small =>
      have eq := e.expr hit
      rw [eq] at small ⊢
      exact .fill lt small
    | write lt small =>
      obtain ⟨i,v⟩ := Bool.and_eq_true_iff.mp hit
      rw [e.expr i] at lt ⊢
      rw [e.expr v] at small ⊢
      exact .write lt small
    | read reg lt read =>
      simp only [Event.freeAt,Bool.and_eq_true] at hit
      refine .read (e.region hit.1.1 reg) ?_ ?_
      · rw [← e.expr hit.1.2]
        cases reg <;> first | exact lt | rw [Area.size,← e.expr (Bool.and_eq_true_iff.mp hit.1.1).2]; exact lt
      · rw [← e.expr hit.2,← e.expr hit.1.2,read]

structure Store where
  block : Nat
  pc : Nat
  words : List (Loc × Expr)
  area : Area := .empty
  loc : Loc := .reg 0

def Store.get (s : Store) (j : Loc) := s.words.find? (fun p => decide (p.1 = j)) |>.map Prod.snd
def Store.read (s : Store) (w r : Nat) := (s.get (.reg r)).filter fun x => decide (x.top < 2^w)
def Store.goto (s : Store) (j : Nat) := {s with block := j,pc := 0}
def Store.live (s : Store) (j : Loc) := s.area ≠ .empty ∧ s.loc = j
instance (s : Store) (j : Loc) : Decidable (s.live j) := by unfold Store.live; infer_instance

def Store.write (s : Store) (d : Loc) (v : Expr) (kill : Option Loc := none) :=
  {s with
    pc := s.pc+1
    words := (d,v)::s.words.filter fun p => decide (p.1 ≠ d ∧ some p.1 ≠ kill)}

def Store.bulk (s : Store) (d : Loc) (a : Area) :=
  {s with pc := s.pc+1,area := a,loc := d,words := s.words.filter fun p => decide (p.1 ≠ d)}

structure Models (ρ : Inputs) (h : Heap) (u : Values) (s : Store) : Prop where
  reg : Region ρ s.area h
  mem : s.area ≠ .empty → u s.loc = some h.datum
  words : ∀ p ∈ s.words, u p.1 = some (.word (p.2.eval ρ))

def source (id : Nat) (mode : BIR.Mode) (s : Store) (u : Values) : Config :=
  (.run ⟨id,⟨s.block,s.pc,u⟩,[]⟩,{memory := .empty,mode})

variable {s : Store} {ρ σ : Inputs} {u : Values} {h : Heap}

theorem Models.get (r : Models ρ h u s) (hit : s.get j = some x) :
    u j = some (.word (x.eval ρ)) := by
  obtain ⟨⟨k,v⟩,hv,rfl⟩ := Option.map_eq_some_iff.mp hit
  have hit := List.find?_some hv
  have eq : k = j := of_decide_eq_true hit
  subst j
  exact r.words _ (List.mem_of_find?_eq_some hv)

def state (id : Nat) (s : Store) (u : Values) : BIR.Generic.State := ⟨id,⟨s.block,s.pc,u⟩,[]⟩

theorem Models.read (r : Models ρ h u s) (hit : s.read w j = some x) (id : Nat) :
    word (state id s u) j = some (x.eval ρ) ∧ x.eval ρ < 2^w ∧
      operand (state id s u) w j = some (x.eval ρ) := by
  obtain ⟨v,ok⟩ := Option.filter_eq_some_iff.mp hit
  have small := Nat.lt_of_le_of_lt (x.bounded ρ) (of_decide_eq_true ok)
  have eq : word (state id s u) j = some (x.eval ρ) := by simp [word,state,r.get v]
  exact ⟨eq,small,by simp [operand,eq,guard,small]⟩

def put (u : Values) (d : Loc) (v : Datum) (kill : Option Loc := none) : Values :=
  fun i => if i = d then some v else if some i = kill then none else u i

theorem Models.write (r : Models ρ h u s) (v : Expr) (ok : ¬s.live d)
    (alive : s.area ≠ .empty → some s.loc ≠ kill) :
    Models ρ h (put u d (.word (v.eval ρ)) kill) (s.write d v kill) := by
  refine ⟨r.reg,fun ne => ?_,?_⟩
  · exact (ite_eq_right (fun eq => ok ⟨ne,eq⟩)).trans
      ((ite_eq_right (alive ne)).trans (r.mem ne))
  intro p mem
  rcases List.mem_cons.mp mem with rfl|prior
  · exact ite_eq_left rfl
  obtain ⟨old,test⟩ := List.mem_filter.mp prior
  obtain ⟨a,b⟩ := of_decide_eq_true test
  exact (ite_eq_right a).trans ((ite_eq_right b).trans (r.words _ old))

theorem Models.bulk (r : Models ρ h u s) (reg : Region ρ a t) (d : Loc) :
    Models ρ t (put u d t.datum) (s.bulk d a) := by
  refine ⟨reg,fun _ => ite_eq_left rfl,?_⟩
  intro p mem
  obtain ⟨old,test⟩ := List.mem_filter.mp mem
  exact (ite_eq_right (of_decide_eq_true test)).trans (r.words _ old)

def Store.freeAt (s : Store) (k : Nat) :=
  s.area.freeAt k && s.words.all fun p => free k p.2

theorem Models.fresh (r : Models ρ h u s) (ok : s.freeAt k) (e : Same k ρ σ) :
    Models σ h u s := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨e.region a r.reg,r.mem,?_⟩
  intro p mem
  rw [← e.expr (List.all_eq_true.mp b _ mem)]
  exact r.words _ mem

end Oath.X64.LLVM.Loops
