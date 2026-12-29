import Oath.Wasm.Heap.Import

/- The fragment has a scalar ABI, a single move-only vector and static
   strings. Locals are allocated in SSA order. A descriptor consists of
   local indices or literal words; moving a descriptor needs no Wasm
   copy. The string arena occupies page 1, above the caller's page.
   The last page is reserved for the stack. -/
namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Datum Values validText sliceWord)
set_option backward.match.sparseCases false

inductive Atom where
  | lit (n : Nat)
  | localAt (i : Nat)

def Atom.op : Atom → Instr
  | .lit n => i64 n
  | .localAt i => .localGet i

def Atom.read (a : Atom) (ts : Types := []) : Seq := [(a.op,ts)]

structure Vec where
  ptr : Atom
  len : Atom
  cap : Atom

inductive Item where
  | num (w : Atom)
  | str (ptr : Nat) (bytes : Bytes)
  | vec (v : Vec)

structure Map where
  top : Nat
  base : Nat := literals
  owner : Option Loc := none
  get : Loc → Option Item

def arguments (n : Nat) : Map :=
  {top := n, get := fun
    | .slot i => if i < n then some (.num (.localAt i)) else none
    | _ => none}

def Map.erase (d : Map) (x : Loc) : Map :=
  {d with
    get := fun y => if y = x then none else d.get y
    owner := if d.owner = some x then none else d.owner}

def Map.put (d : Map) (x : Loc) (t : Item) : Map :=
  {d with
    get := fun y => if y = x then some t else d.get y
    owner := match t with | .vec _ => some x | _ => d.owner}

def Map.bump (d : Map) := {d with top := d.top+1}
def Map.extend (d : Map) (n : Nat) := {d with base := d.base+n}

def assign (v : Values) (x : Loc) (a : Datum) : Values :=
  fun y => if y = x then some a else v y
def erase (v : Values) (x : Loc) : Values :=
  fun y => if y = x then none else v y

def Known (c : Site) (ls : Locals) (top : Nat) (a : Atom) (z : Nat) :=
  z < 2^64 ∧ match a with
    | .lit n => z = n
    | .localAt i => i < top ∧ Has c ls i z

def Content (m : Memory) (p n : Nat) (a : Nat → Datum) :=
  ∀ i, i < n → ∃ z, a i = .word z ∧ z < 256 ∧ m.load (p+i) 1 = some z

structure Buffer (c : Site) (ls : Locals) (m : Memory) (top : Nat)
    (v : Vec) (p n k : Nat) (a : Nat → Datum) : Prop where
  ptr : Known c ls top v.ptr p
  len : Known c ls top v.len n
  cap : Known c ls top v.cap k
  room : Region p k
  size : n ≤ k
  cells : Content m p n a

def Holds (c : Site) (ls : Locals) (m : Memory) (top base : Nat) : Item → Datum → Prop
  | .num x,a => ∃ z, a = .word z ∧ Known c ls top x z
  | .str p xs,a =>
    a = .text xs ∧ validText xs ∧ literals ≤ p ∧ p+xs.length ≤ base ∧
      Cells m p .byte xs.length (sliceWord xs)
  | .vec v,a => ∃ p n k f, a = .buffer (.word 8) n f ∧ Buffer c ls m top v p n k f

def Live (d : Map) (c : Site) (ls : Locals) (m : Memory) (values : Values) :=
  literals ≤ d.base ∧ d.base ≤ heapStart ∧
  ∀ x t, d.get x = some t →
    (∀ v, t = .vec v → d.owner = some x) ∧
    ∃ a, values x = some a ∧ Holds c ls m d.top d.base t a

variable {d : Map} {c : Site} {ls : Locals} {m u : Memory} {r : Ram} {v : Values}
  {x y : Loc} {a : Datum} {t : Item} {w : Atom} {top p n k z i : Nat}

theorem Known.read (h : Known c ls top w z) {xs : Stack} :
    Flow c r ls xs (w.read (types xs)) r ls (raw z::xs) := by
  cases w with
  | lit j => rw [show z = j from h.2] at *; exact .lit h.1
  | localAt j =>
    have a : Has c ls j z := h.2.2
    exact .get a.1 a.2

theorem Known.bump (h : Known c ls top w z) (n : Nat) :
    Known c (Structural.put ls top (raw n)) (top+1) w z := by
  refine ⟨h.1,?_⟩
  cases w with
  | lit => exact h.2
  | localAt j =>
    have a : j < top ∧ Has c ls j z := h.2
    exact ⟨Nat.lt_succ_of_lt a.1,a.2.1,(read_other (Nat.ne_of_lt a.1)).trans a.2.2⟩

theorem fresh (ty : c.ty top = some .i64) (lt : z < 2^64) :
    Known c (Structural.put ls top (raw z)) (top+1) (.localAt top) z :=
  ⟨lt,Nat.lt_succ_self _,ty,read_after ty⟩

theorem Holds.bump (h : Holds c ls m top p t a) (n : Nat) :
    Holds c (Structural.put ls top (raw n)) m (top+1) p t a := by
  cases t with
  | num =>
    obtain ⟨z,rfl,h⟩ := h
    exact ⟨z,rfl,h.bump n⟩
  | str => exact h
  | vec =>
    obtain ⟨p,l,k,f,rfl,h⟩ := h
    exact ⟨p,l,k,f,rfl,h.ptr.bump n,h.len.bump n,h.cap.bump n,h.room,h.size,h.cells⟩

theorem Live.bump (h : Live d c ls m v) (n : Nat) :
    Live d.bump c (Structural.put ls d.top (raw n)) m v := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x t get
  obtain ⟨own,a,hit,ok⟩ := h.2.2 _ _ get
  exact ⟨own,a,hit,ok.bump n⟩

theorem Live.erase (h : Live d c ls m v) (x : Loc) :
    Live (d.erase x) c ls m (Heap.erase v x) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro y t get
  by_cases eq : y = x
  · simp [Map.erase,eq] at get
  simp only [Map.erase,Heap.erase,ite_eq_right eq] at get ⊢
  obtain ⟨own,a⟩ := h.2.2 _ _ get
  refine ⟨fun b hb => ?_,a⟩
  rw [own b hb,ite_eq_right (fun e => eq (Option.some.inj e))]

theorem Live.put (h : Live d c ls m v) (held : Holds c ls m d.top d.base t a)
    (single : ∀ b, t = .vec b → d.owner = none) (x : Loc) :
    Live (d.put x t) c ls m (assign v x a) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro y u get
  by_cases eq : y = x
  · subst y
    simp only [Map.put,assign,ite_true] at get ⊢
    cases get
    exact ⟨by rintro b rfl; rfl,_,rfl,held⟩
  simp only [Map.put,assign,ite_eq_right eq] at get ⊢
  obtain ⟨own,a⟩ := h.2.2 _ _ get
  refine ⟨fun b hb => ?_,a⟩
  cases t with
  | vec t => cases (single t rfl).symm.trans (own _ hb)
  | _ => exact own _ hb

theorem Live.heap (h : Live d c ls m v) (free : d.owner = none)
    (patch : Patch m u heapStart heapBytes) : Live d c ls u v := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x t get
  obtain ⟨own,a,hit,ok⟩ := h.2.2 _ _ get
  refine ⟨own,a,hit,?_⟩
  cases t with
  | num => exact ok
  | str =>
    obtain ⟨eq,good,lo,hi,cells⟩ := ok
    exact ⟨eq,good,lo,hi,cells.keep patch (.inl (by
      rw [Lane.bytes,Nat.one_mul]; exact Nat.le_trans hi h.2.1))⟩
  | vec t => cases free.symm.trans (own t rfl)

theorem Live.extend (h : Live d c ls m v) (room : d.base+n ≤ heapStart)
    (patch : Patch m u d.base n) : Live (d.extend n) c ls u v := by
  refine ⟨Nat.le_trans h.1 (Nat.le_add_right ..),room,?_⟩
  intro x t get
  obtain ⟨own,a,hit,ok⟩ := h.2.2 _ _ get
  refine ⟨own,a,hit,?_⟩
  cases t with
  | num => exact ok
  | str =>
    obtain ⟨eq,good,lo,hi,cells⟩ := ok
    exact ⟨eq,good,lo,Nat.le_trans hi (Nat.le_add_right ..),cells.keep patch (.inl (by
      rw [Lane.bytes,Nat.one_mul]; exact hi))⟩
  | vec =>
    obtain ⟨p,l,k,f,rfl,b⟩ := ok
    refine ⟨p,l,k,f,rfl,b.ptr,b.len,b.cap,b.room,b.size,?_⟩
    intro i lt
    obtain ⟨z,eq,sz,load⟩ := b.cells i lt
    exact ⟨z,eq,sz,patch.load load (.inr (Nat.le_trans room (Nat.le_trans b.room.1
      (Nat.le_add_right ..))))⟩

theorem Live.num (h : Live d c ls m v) (get : d.get x = some (.num w)) :
    ∃ z, v x = some (.word z) ∧ Known c ls d.top w z := by
  obtain ⟨_,_,hit,z,rfl,h⟩ := h.2.2 _ _ get
  exact ⟨z,hit,h⟩

theorem Live.vec {b : Vec} (h : Live d c ls m v) (get : d.get x = some (.vec b)) :
    d.owner = some x ∧ (d.erase x).owner = none ∧
    ∃ p n k f, v x = some (.buffer (.word 8) n f) ∧ Buffer c ls m d.top b p n k f := by
  obtain ⟨own,_,hit,p,n,k,f,rfl,h⟩ := h.2.2 _ _ get
  exact ⟨own _ rfl,by simp [Map.erase,own _ rfl],p,n,k,f,hit,h⟩

theorem Live.str {s : BIR.Generic.State} {xs : Bytes} (h : Live d c ls m s.frame.get)
    (get : d.get (.reg i) = some (.str p xs)) :
    BIR.Generic.text s i = some xs ∧ p+xs.length ≤ heapStart ∧
      Cells m p .byte xs.length (sliceWord xs) := by
  obtain ⟨_,_,hit,rfl,good,_,hi,cells⟩ := h.2.2 _ _ get
  exact ⟨BIR.Generic.text_iff.mpr ⟨hit,good⟩,Nat.le_trans hi h.2.1,cells⟩

theorem Live.write (h : Live d c ls m v) (val : Known c ls d.top w z) (x : Loc) :
    Live (d.put x (.num w)) c ls m (assign v x (.word z)) :=
  h.put (t := .num w) ⟨z,rfl,val⟩ (by nofun) x

theorem Live.buffer {b : Vec} {f : Nat → Datum} (h : Live d c ls m v)
    (free : d.owner = none) (val : Buffer c ls m d.top b p n k f) (x : Loc) :
    Live (d.put x (.vec b)) c ls m (assign v x (.buffer (.word 8) n f)) :=
  h.put (t := .vec b) ⟨p,n,k,f,rfl,val⟩ (fun _ _ => free) x

theorem reset (v : Values) (x : Loc) (a : Datum) : assign (erase v x) x a = assign v x a := by
  funext y
  unfold assign erase
  split <;> rfl

end Oath.Wasm.Structural.Heap
