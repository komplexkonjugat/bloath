import Oath.Wasm.LLVM.Optimized.Ranges

/- The shadow image records only public stores. The real memory can differ
   anywhere in the private window. A live block additionally relates each
   byte of a particular reservation to a symbolic BIR array. -/
namespace Oath.Wasm.LLVM.Optimized
open Structural.Linear (Patch Cells replaced copied can_copy can_store)
open Loops (Image Fits T)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Window where
  low : Nat := 0
  top : Nat := 0

def Window.size (w : Window) := w.top-w.low

structure Policy where
  stack : Window := {}
  owner : Nat := 0
  trapSP : Option Nat := none
  cyclic : Bool := false

def Policy.area (w : Policy) : Loops.Area :=
  ⟨w.stack.low,w.stack.size,w.trapSP.map (0,·)⟩

def Policy.onTrap (w : Policy) (gs : List Value) :=
  match w.trapSP with
  | none => gs
  | some sp => gs.set 0 (word .i32 sp)

def Window.ready (w : Window) (p : Spec) (s : Instance) :=
  decide (w.low = w.top ∨ (w.low < w.top ∧ s.globals.head? = some (word .i32 w.top) ∧
    w.top < 2^32 ∧ (p.physical = 0 ∨ w.top ≤ p.base ∨ p.base+20 ≤ w.low)))

def Window.contains (w : Window) (gs : List Value) (ceiling base n : Nat) :=
  gs.head?.any fun sp => decide (sp.ty = .i32 ∧ w.low ≤ sp.bits ∧ sp.bits ≤ base ∧
    base+n ≤ ceiling ∧ ceiling ≤ w.top)

theorem Window.patch {w : Window} {m u : Memory} {a n cap gs}
    (h : w.contains gs cap a n) (p : Patch m u a n) : Patch m u w.low w.size := by
  obtain ⟨_,_,ok⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨_,l,b,t,c⟩ := of_decide_eq_true ok
  have low := Nat.le_trans l b
  have hi := Nat.le_trans t c
  exact p.extend low (by rw [size,Nat.add_sub_of_le
    (Nat.le_trans low (Nat.le_trans (Nat.le_add_right ..) hi))]; exact hi)

structure Region where
  base : Nat
  buf : Buffer

def Region.live (ρ : Env) (m : Memory) (b : Region) :=
  Cells m b.base .byte b.buf.len (b.buf.data ρ)

def disjoint (a n b k : Nat) := decide (a+n ≤ b ∨ b+k ≤ a)

structure Layout where
  shadow : Memory
  reports : List (Nat × Nat) := []
  regions : List Region := []
  ceilings : List Nat := []
  redZone : Bool := false

def Layout.ceiling (l : Layout) (w : Window) := l.ceilings.head?.getD w.top

structure Live (p : Image) (w : Window) (spec : Spec) (l : Layout) (ρ : Env) (m : Memory) : Prop where
  bytes : Patch l.shadow m w.low w.size
  publicBytes : Patch p.mem l.shadow spec.base 20
  clean : l.reports = [] → l.shadow = p.mem
  arrays : ∀ b ∈ l.regions, Region.live ρ m b

namespace Live
variable {p : Image} {w : Window} {spec : Spec} {l : Layout} {ρ : Env} {m u : Memory}

theorem fits (h : Live p w spec l ρ m) : Fits p m :=
  ⟨h.bytes.pages.trans h.publicBytes.pages,h.bytes.limit.trans h.publicBytes.limit⟩

theorem room (h : Live p w spec l ρ m) : m.size = p.mem.size := by
  rw [Memory.size,Memory.size,h.fits.1]

def insert (l : Layout) (b : Region) :=
  {l with regions := b::l.regions.filter fun r => disjoint b.base b.buf.len r.base r.buf.len}

theorem inserted (h : Live p w spec l ρ m) (b : Region)
    (patch : Patch m u b.base b.buf.len) (area : Patch m u w.low w.size)
    (cells : Region.live ρ u b) : Live p w spec (insert l b) ρ u := by
  refine ⟨h.bytes.trans area,h.publicBytes,h.clean,?_⟩
  intro r hit
  rcases List.mem_cons.mp hit with rfl|hit
  · exact cells
  obtain ⟨mem,sep⟩ := List.mem_filter.mp hit
  apply (h.arrays r mem).keep patch
  rw [show Structural.Linear.Lane.byte.bytes = 1 from rfl,Nat.one_mul]
  exact (of_decide_eq_true sep).symm

theorem publicStore (h : Live p w spec l ρ m) {a v : Nat} {s : Memory}
    (lo : spec.base ≤ a) (hi : a+4 ≤ spec.base+20)
    (old : l.shadow.store a 4 v = some s) (new : m.store a 4 v = some u) :
    Live p w spec {l with shadow := s,reports := (a,v)::l.reports,regions := []} ρ u := by
  have x := replaced old
  have y := replaced new
  refine ⟨⟨y.pages.trans (h.bytes.pages.trans x.pages.symm),
    y.limit.trans (h.bytes.limit.trans x.limit.symm),?_⟩,h.publicBytes.trans (x.extend lo hi),
    (fun e => nomatch e),fun _ e => nomatch e⟩
  intro i outside
  by_cases hit : a ≤ i ∧ i < a+4
  · let j : Fin 4 := ⟨i-a,Nat.sub_lt_left_of_lt_add hit.1 hit.2⟩
    rw [← Nat.add_sub_of_le hit.1]
    exact (Memory.store_byte new j).trans (Memory.store_byte old j).symm
  · rw [Memory.replace_outside new hit,Memory.replace_outside old hit,h.bytes.outside i outside]

theorem transfer (h : Live p w spec l ρ m) {a : Nat} {r : Record}
    (sep : w.low+w.size ≤ a ∨ a+20 ≤ w.low)
    (record : l.shadow.record a = some r.words) (flag : l.shadow.load (a+16) 4 = some 2) :
    m.record a = some r.words ∧ m.load (a+16) 4 = some 2 := by
  obtain ⟨_,a0,record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_,a1,record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_,a2,record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_,a3,record⟩ := Option.bind_eq_some_iff.mp record
  have miss (n : Nat) (small : n+4 ≤ 20) : a+n+4 ≤ w.low ∨ w.low+w.size ≤ a+n :=
    sep.symm.imp (fun hi => by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left small _) hi)
      fun lo => Nat.le_trans lo (Nat.le_add_right ..)
  refine ⟨?_,h.bytes.load flag (miss 16 (by decide))⟩
  rw [Memory.record,h.bytes.load a0 (miss 0 (by decide)),h.bytes.load a1 (miss 4 (by decide)),
    h.bytes.load a2 (miss 8 (by decide)),h.bytes.load a3 (miss 12 (by decide))]
  exact record
end Live

def atIndex (g : Cuts) (x : E) (off base n : Nat) :
    Build fun i : E => ∀ ρ, On g ρ →
      (word .i32 (x.eval ρ)).bits + off = base + i.eval ρ ∧ i.eval ρ < n :=
  match x with
  | .num a =>
    let b := (word .i32 a).bits+off
    if h : base ≤ b ∧ b-base < n then
      some ⟨.num (b-base),fun _ _ => ⟨(Nat.add_sub_of_le h.1).symm,h.2⟩⟩
    else none
  | .bin (.add 32) (.num a) i => do
    let ok ← limit g i n
    if h : a+off = base ∧ a+n ≤ 2^32 then
      return ⟨i,by
        intro ρ e
        have lt := ok.down ρ e
        have small := Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt a) h.2
        refine ⟨?_,lt⟩
        change ((a+i.eval ρ)%2^32)%2^32+off = _
        rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.add_right_comm,h.1]⟩
    else none
  | _ => none

def locate (g : Cuts) (l : Layout) (x : E) (off : Nat) :
    Build fun z : Region × E => z.1 ∈ l.regions ∧ ∀ ρ, On g ρ →
      (word .i32 (x.eval ρ)).bits + off = z.1.base + z.2.eval ρ ∧ z.2.eval ρ < z.1.buf.len := do
  let r ← l.regions.attach.find? fun b => (atIndex g x off b.val.base b.val.buf.len).isSome
  let i ← atIndex g x off r.val.base r.val.buf.len
  return ⟨(r.val,i.val),r.property,i.property⟩

end Oath.Wasm.LLVM.Optimized
