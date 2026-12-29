import Oath.Wasm.Values

/- The page count is part of the domain of the store. Initial allocation
   and successful growth zero-initialize bytes. Out-of-domain addresses
   never denote a cell, including after a failed growth. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

def pageSize := 65536
abbrev Octet := Fin 256

structure Memory where
  pages : Nat
  limit : Nat
  bounded : pages ≤ limit
  capped : limit ≤ 65536
  cells : Fin (pageSize * pages) → Octet

namespace Memory

abbrev size (m : Memory) := pageSize * m.pages

def allocate (l : Limits) : Option Memory :=
  let lim := l.upper.elim 65536 id
  if h : l.lower ≤ lim ∧ lim ≤ 65536 then some ⟨l.lower,lim,h.1,h.2,fun _ => 0⟩
  else none

def grow (m : Memory) (n : Nat) : Option Memory :=
  if h : m.pages+n ≤ m.limit then
    some ⟨m.pages+n,m.limit,h,m.capped,fun i =>
      if old : i.val < m.size then m.cells ⟨i.val,old⟩ else 0⟩
  else none

def read (m : Memory) (i : Nat) : Option Octet :=
  if h : i < m.size then some (m.cells ⟨i,h⟩) else none

def within {start n bound : Nat} (h : start+n ≤ bound) (i : Fin n) : Fin bound :=
  ⟨start+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt start) h⟩

-- Use mathematical addition for the effective address and extent. A
-- wrapped 32-bit sum must never turn an out-of-bounds access into a hit.
def load (m : Memory) (addr n : Nat) : Option Nat :=
  if h : addr+n ≤ m.size then
    some (little (List.ofFn fun i : Fin n => (m.cells (within h i)).val))
  else none

def replace (m : Memory) (addr n : Nat) (src : Fin n → Octet) : Option Memory :=
  if addr+n ≤ m.size then
    some {m with cells := (fun i =>
      if h : addr ≤ i.val ∧ i.val < addr+n then
        src ⟨i.val-addr,Nat.sub_lt_left_of_lt_add h.1 h.2⟩
      else m.cells i)}
  else none

def octet (x : Nat) : Octet := ⟨x%256,Nat.mod_lt _ (by decide)⟩

def store (m : Memory) (addr n x : Nat) :=
  m.replace addr n fun i => octet (x / 256^i.val)

def fill (m : Memory) (dst byte n : Nat) := m.replace dst n fun _ => octet byte

-- All reads come from the old store, even when the regions overlap.
def copy (m : Memory) (dst src n : Nat) : Option Memory :=
  if h : src+n ≤ m.size then m.replace dst n (fun i => m.cells (within h i))
  else none

def init (m : Memory) (bytes : Bytes) (dst src n : Nat) : Option Memory :=
  if h : src+n ≤ bytes.length ∧ bytes.all (· < 256) then
    m.replace dst n fun i => octet (bytes.get (within h.1 i))
  else none

variable {m m' : Memory} {addr n x dst src : Nat} {data : Fin n → Octet}

theorem read_bound {v : Octet} (ok : m.read addr = some v) : addr < m.size ∧ v.val < 256 := by
  unfold read at ok
  split at ok
  · next bound => exact ⟨bound,v.isLt⟩
  · contradiction

theorem load_bound (ok : m.load addr n = some x) : addr+n ≤ m.size := by
  unfold load at ok
  split at ok
  · assumption
  · contradiction

theorem replace_bound (ok : m.replace addr n data = some m') :
    addr+n ≤ m.size ∧ m'.pages = m.pages ∧ m'.limit = m.limit := by
  unfold replace at ok
  split at ok
  · next bound => cases ok; exact ⟨bound,rfl,rfl⟩
  · contradiction

theorem replace_inside (ok : m.replace addr n data = some m') (i : Fin n) :
    m'.read (addr+i.val) = some (data i) := by
  have hit : addr+i.val < m.size := (within (replace_bound ok).1 i).isLt
  unfold replace at ok
  split at ok
  · cases ok
    have range : addr ≤ addr+i.val ∧ addr+i.val < addr+n :=
      ⟨Nat.le_add_right ..,Nat.add_lt_add_left i.isLt _⟩
    dsimp only [read,size]
    unfold size at hit
    rw [dite_eq_left hit]
    rw [dite_eq_left range]
    exact congrArg (fun j => some (data j)) (Fin.ext (Nat.add_sub_cancel_left ..))
  · contradiction

theorem replace_outside (ok : m.replace addr n data = some m')
    (miss : ¬(addr ≤ x ∧ x < addr+n)) : m'.read x = m.read x := by
  unfold replace at ok
  split at ok
  · cases ok
    dsimp only [read,size]
    by_cases h : x < pageSize * m.pages
    · rw [dite_eq_left h,dite_eq_left h,dite_eq_right miss]
    · rw [dite_eq_right h,dite_eq_right h]
  · contradiction

theorem store_byte (ok : m.store addr n x = some m') (i : Fin n) :
    m'.read (addr+i.val) = some (octet (x / 256^i.val)) :=
  replace_inside ok i

theorem copy_bounds (ok : m.copy dst src n = some m') :
    src+n ≤ m.size ∧ dst+n ≤ m.size := by
  unfold copy at ok
  split at ok
  · next bound => exact ⟨bound,(replace_bound ok).1⟩
  · contradiction

theorem init_bounds {bytes : Bytes} (ok : m.init bytes dst src n = some m') :
    src+n ≤ bytes.length ∧ dst+n ≤ m.size := by
  unfold init at ok
  split at ok
  · next bound => exact ⟨bound.1,(replace_bound ok).1⟩
  · contradiction

theorem growth (ok : m.grow n = some m') :
    m'.pages = m.pages+n ∧ m'.limit = m.limit ∧ m'.pages ≤ m.limit ∧
      (∀ i, i < m.size → m'.read i = m.read i) ∧
      (∀ i, m.size ≤ i → i < m'.size → m'.read i = some 0) := by
  unfold grow at ok
  split at ok
  · next bound =>
    cases ok
    refine ⟨rfl,rfl,bound,?_,?_⟩
    · intro i old
      have big := Nat.lt_of_lt_of_le old (Nat.mul_le_mul_left pageSize (Nat.le_add_right m.pages n))
      dsimp only [read,size]
      unfold size at old
      rw [dite_eq_left big,dite_eq_left old,dite_eq_left old]
    · intro i lo hi
      unfold read
      rw [dite_eq_left hi]
      dsimp only
      rw [dite_eq_right (Nat.not_lt_of_ge lo)]
  · contradiction

end Memory
end Oath.Wasm
