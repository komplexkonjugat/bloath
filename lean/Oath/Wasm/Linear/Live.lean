import Oath.Wasm.Linear.Access

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Form Datum Values sliceWord)
set_option backward.match.sparseCases false

def tag : Form → Nat
  | .variant _ k => k
  | _ => 0

def payload (f : Form) (vs : List Nat) := sliceWord (tag f :: vs)

-- A view owns no frame bytes. Its base and length are separate i64
-- parameters. All addresses below sp are inaccessible to local writes.
inductive Holds (s : Space) (d : Plan) (l : Layout) (c : Site) (r : Ram) (ls : Locals)
    (x : Loc) : Kind → Datum → Prop where
  | scalar : a < 2^64 → Has c ls (d.addr l x) a → Holds s d l c r ls x .scalar (.word a)
  | owned : Cells r.mem (r.sp+d.offset l x) k n f →
      Holds s d l c r ls x (.owned k n) (.owned k.bits n f)
  | view {slot base : Nat} {vs : List Nat} {extent : Option Nat} :
      x = .slot slot → d.views.idxOf slot < d.views.length →
      mapped s base vs.length → extent.all (· == vs.length) →
      Has c ls (d.addr l x) base → Has c ls (d.lengthSlot l slot) vs.length →
      Cells r.mem base .full vs.length (sliceWord vs) →
      Holds s d l c r ls x (.view extent) (.slice 32 vs)
  | fields {vs : List Nat} {cap : Nat} {f : Form} : vs.length ≤ cap →
      Cells r.mem (r.sp+d.offset l x) .wide (vs.length+1) (payload f vs) →
      Holds s d l c r ls x (.fields cap) (f.pack (vs.map Datum.word))

def Live (s : Space) (d : Plan) (l : Layout) (c : Site) (r : Ram) (ls : Locals) (v : Values) :=
  ∀ x a, v x = some a → l.has x ∧ Holds s d l c r ls x (d.kind l x) a

def Scalar (d : Plan) (l : Layout) (x : Loc) :=
  l.has x && decide (d.kind l x = .scalar)

structure Window (s : Space) (d : Plan) (r : Ram) : Prop where
  valid : s.valid
  pages : r.mem.pages = s.pages
  low : s.floor ≤ r.sp
  high : r.sp+d.size ≤ r.mem.size

variable {s : Space} {d : Plan} {l : Layout} {c c' : Site} {ls ls' : Locals} {r : Ram}
  {x y : Loc} {v : Values} {a : Datum} {f : BIR.Frame Datum} {q : Kind} {u : Memory}
  {i z b n : Nat}

theorem Window.space (w : Window s d r) : 16 ≤ r.sp :=
  Nat.le_trans (of_decide_eq_true w.valid).1 w.low

theorem Window.bound (w : Window s d r) (x : Loc) :
    r.sp + d.offset l x + (d.kind l x).bytes ≤ r.mem.size := by
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (fits ..) _) w.high

theorem Window.small (w : Window s d r) (x : Loc) :
    (d.kind l x).bytes < 2^32 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 16)
    (Nat.le_trans w.space (Nat.le_add_right ..)))) (Nat.le_trans (w.bound x) (mem_cap _))

theorem Has.move (h : Has c ls i z) (eq : c'.fn = c.fn) : Has c' ls i z := by
  refine ⟨?_,(Site.get_move eq ls _).trans h.2⟩
  unfold Site.ty; rw [eq]; exact h.1

theorem Has.other (h : Has c ls i z) (ne : i ≠ b) : Has c (put ls b (raw n)) i z :=
  ⟨h.1,(read_other ne).trans h.2⟩

theorem Holds.transport (h : Holds s d l c r ls x q a)
    (keep : ∀ z, Has c ls (d.addr l x) z → Has c' ls' (d.addr l x) z)
    (lens : ∀ i z, d.views.idxOf i < d.views.length → Has c ls (d.lengthSlot l i) z →
      Has c' ls' (d.lengthSlot l i) z) :
    Holds s d l c' r ls' x q a := by
  cases h with
  | scalar lt val => exact .scalar lt (keep _ val)
  | owned data => exact .owned data
  | fields cap data => exact .fields cap data
  | view slot ix ok len base size data =>
    exact .view slot ix ok len (keep _ base) (lens _ _ ix size) data

theorem Holds.patch (h : Holds s d l c r ls x q a) (p : Patch r.mem u b n)
    (low : s.floor ≤ b)
    (miss : r.sp+d.offset l x+q.bytes ≤ b ∨ b+n ≤ r.sp+d.offset l x) :
    Holds s d l c {r with mem := u} ls x q a := by
  cases h with
  | scalar lt val => exact .scalar lt val
  | owned data => exact .owned (data.keep p miss)
  | @fields vs cap form le data =>
    refine .fields le (data.keep p (miss.imp_left ?_))
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.succ_le_succ le)) _)
  | @view slot base vs extent eq ix ok len addr size data =>
    refine .view eq ix ok len addr size ?_
    intro j lt
    have last := Nat.le_trans (mapped_index ok lt).2.1 low
    exact ⟨p.load (data j lt).1 (.inl last),(data j lt).2⟩

theorem Live.move (h : Live s d l c r ls v) (eq : c'.fn = c.fn) :
    Live s d l c' r ls v := by
  intro x a hit
  obtain ⟨has,data⟩ := h _ _ hit
  exact ⟨has,data.transport (fun _ z => z.move eq) (fun _ _ _ z => z.move eq)⟩

theorem Live.pc (h : Live s d l c r ls v) (le : l.arity ≤ l.slots) (z : Nat) :
    Live s d l c r (put ls (d.physical l).pc (raw z)) v := by
  intro x a hit
  obtain ⟨has,data⟩ := h _ _ hit
  refine ⟨has,data.transport (fun _ v => v.other (Nat.ne_of_lt (addr_lt d has))) ?_⟩
  intro i _ ix v
  exact v.other (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt le ix)
    (Nat.le_add_right ..)))

theorem Live.word (h : Live s d l c r ls v) (hit : v x = some (.word z)) :
    z < 2^64 ∧ Has c ls (d.addr l x) z := by
  obtain ⟨_,data⟩ := h _ _ hit
  generalize d.kind l x = k at data
  generalize eq : Datum.word z = val at data
  cases data with
  | scalar small h => cases eq; exact ⟨small,h⟩
  | @fields _ _ form => cases form <;> contradiction
  | _ => contradiction

theorem Live.scalar (h : Live s d l c r ls v) (hit : v x = some a)
    (ty : d.kind l x = .scalar) :
    ∃ z, a = .word z ∧ z < 2^64 ∧ Has c ls (d.addr l x) z := by
  have data := (h _ _ hit).2
  rw [ty] at data
  cases data with | scalar small val => exact ⟨_,rfl,small,val⟩

theorem Live.assign (h : Live s d l c r ls f.get) (dst : Scalar d l x)
    (ty : c.ty (d.addr l x) = some .i64) (lt : z < 2^64) (kill : Option Loc) :
    Live s d l c r (put ls (d.addr l x) (raw z)) (f.write x (.word z) kill).get := by
  obtain ⟨has,k⟩ := Bool.and_eq_true_iff.mp dst
  intro y a hit
  simp only [BIR.Frame.write] at hit
  split at hit
  · next eq =>
    subst y; cases hit; rw [of_decide_eq_true k]
    exact ⟨has,.scalar lt ⟨ty,read_after ty⟩⟩
  · next ne =>
    split at hit
    · contradiction
    · obtain ⟨mem,old⟩ := h _ _ hit
      exact ⟨mem,old.transport (fun _ g => g.other (addr_ne d mem has ne))
        (fun _ _ ix g => g.other (Ne.symm (addr_gap d l x ix)))⟩

theorem Live.object (h : Live s d l c r ls f.get) (w : Window s d r) (dst : l.has x)
    (p : Patch r.mem u (r.sp+d.offset l x) (d.kind l x).bytes)
    (data : Holds s d l c {r with mem := u} ls x (d.kind l x) a) (kill : Option Loc) :
    Live s d l c {r with mem := u} ls (f.write x a kill).get := by
  intro y b hit
  simp only [BIR.Frame.write] at hit
  split at hit
  · next eq => subst y; cases hit; exact ⟨dst,data⟩
  · next ne =>
    split at hit
    · contradiction
    · obtain ⟨mem,old⟩ := h _ _ hit
      refine ⟨mem,old.patch p (Nat.le_trans w.low (Nat.le_add_right ..)) ?_⟩
      rw [Nat.add_assoc,Nat.add_assoc r.sp]
      exact (separate d mem dst ne).imp (fun h => Nat.add_le_add_left h _)
        (fun h => Nat.add_le_add_left h _)

theorem Live.suspended (h : Live s d l c r ls v) (low : s.floor ≤ b)
    (p : Patch r.mem u b n) (below : b+n ≤ r.sp) :
    Live s d l c {r with mem := u} ls v := by
  intro x a hit
  obtain ⟨has,old⟩ := h _ _ hit
  exact ⟨has,old.patch p low (.inr (Nat.le_trans below (Nat.le_add_right ..)))⟩

end Oath.Wasm.Structural.Linear
