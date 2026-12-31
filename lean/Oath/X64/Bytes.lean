/- Random access to the supplied octets. Arithmetic is in Nat, including
   the checks on exclusive ends; an ELF64 sum never wraps back into range. -/
namespace Oath.X64
set_option backward.match.sparseCases false

abbrev Bytes := Array UInt8
abbrev Octets := List UInt8

def ascii (s : String) : Octets := s.toUTF8.data.toList

def fits (limit start count : Nat) : Bool :=
  start + count ≤ limit && start + count < 2^64

namespace Bytes

def slice (a : Bytes) (i n : Nat) : Option Bytes :=
  if fits a.size i n then some (a.extract i (i+n)) else none

def little (a : Bytes) : Nat := a.toList.foldr (fun b v => b.toNat + 256*v) 0

def word (a : Bytes) (i n : Nat) : Option Nat := (slice a i n).map little
def u8 (a : Bytes) (i : Nat) := word a i 1
def u16 (a : Bytes) (i : Nat) := word a i 2
def u32 (a : Bytes) (i : Nat) := word a i 4
def u64 (a : Bytes) (i : Nat) := word a i 8

-- A string table supplies its own exclusive end. The terminator must
-- occur inside the table, even when the next section starts with zero.
def terminator (a : Bytes) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => do
    let b ← a[i]?
    if b = 0 then return i else terminator a (i+1) n

def cstring (a : Bytes) (i stop : Nat) : Option Octets :=
  if i < stop ∧ stop ≤ a.size ∧ stop < 2^64 then do
    let j ← terminator a i (stop-i)
    return (← slice a i (j-i)).toList
  else none

/-- Agreement is pointwise and does not require the two files to have
    the same length or to agree outside the requested window. -/
def Agrees (a b : Bytes) (i n : Nat) : Prop :=
  ∀ j, i ≤ j → j < i+n → a[j]? = b[j]?

theorem extract_window {a b : Bytes} {i n : Nat} (ha : i+n ≤ a.size) (hb : i+n ≤ b.size)
    (same : Agrees a b i n) : a.extract i (i+n) = b.extract i (i+n) := by
  have loop (acc : Bytes) : Array.extract.loop a n i acc = Array.extract.loop b n i acc := by
    induction n generalizing i acc with
    | zero => simp [Array.extract.loop]
    | succ n ih =>
      have first : i < i+n.succ := Nat.lt_add_of_pos_right (Nat.succ_pos n)
      have ia := Nat.lt_of_lt_of_le first ha
      have ib := Nat.lt_of_lt_of_le first hb
      have eq := same i (Nat.le_refl _) first
      rw [Array.getElem?_eq_getElem ia, Array.getElem?_eq_getElem ib] at eq
      unfold Array.extract.loop
      rw [dite_eq_left ia, dite_eq_left ib]
      change Array.extract.loop a n (i+1) (acc.push a[i]) =
        Array.extract.loop b n (i+1) (acc.push b[i])
      rw [Option.some.inj eq]
      exact ih (by rw [Nat.succ_add]; exact ha) (by rw [Nat.succ_add]; exact hb)
        (fun j l u => same j (Nat.le_of_succ_le l) (by rwa [Nat.succ_add] at u)) _
  unfold Array.extract
  simp only [Nat.min_eq_left ha, Nat.min_eq_left hb, show (i+n).sub i = n from Nat.add_sub_cancel_left i n]
  exact loop _

theorem slice_sound {a : Bytes} {i n : Nat} {xs : Bytes} (h : slice a i n = some xs) :
    i+n ≤ a.size ∧ i+n < 2^64 ∧ xs.size = n ∧ xs = a.extract i (i+n) ∧
    ∀ b : Bytes, i+n ≤ b.size → Agrees a b i n → slice b i n = some xs := by
  unfold slice at h
  split at h
  next ok =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases h
    refine ⟨ok.1,ok.2,?_,rfl,?_⟩
    · rw [Array.size_extract, Nat.min_eq_left ok.1, Nat.add_sub_cancel_left]
    · intro b hb same
      rw [slice, ite_eq_left (by simp [fits,hb,ok.2]), extract_window ok.1 hb same]
  next => contradiction

def Read (a : Bytes) (i n v : Nat) : Prop :=
  i+n ≤ a.size ∧ i+n < 2^64 ∧ little (a.extract i (i+n)) = v ∧
    ∀ b : Bytes, i+n ≤ b.size → Agrees a b i n → word b i n = some v

theorem word_sound (h : word a i n = some v) : Read a i n v := by
  obtain ⟨xs,get,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨le,small,_,rfl,window⟩ := slice_sound get
  exact ⟨le,small,rfl,fun b hb same => by rw [word,window b hb same]; rfl⟩

theorem u8_sound (h : u8 a i = some v) : Read a i 1 v := word_sound h
theorem u16_sound (h : u16 a i = some v) : Read a i 2 v := word_sound h
theorem u32_sound (h : u32 a i = some v) : Read a i 4 v := word_sound h
theorem u64_sound (h : u64 a i = some v) : Read a i 8 v := word_sound h

theorem terminator_sound {a : Bytes} {i n j : Nat} (h : terminator a i n = some j) :
    i ≤ j ∧ j < i+n ∧ a[j]? = some 0 ∧
    ∀ b : Bytes, (∀ k, i ≤ k → k ≤ j → a[k]? = b[k]?) → terminator b i n = some j := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    cases atI : a[i]? with
    | none => simp [terminator,atI] at h
    | some x =>
      by_cases zero : x = 0
      · subst x
        simp [terminator,atI] at h
        subst j
        refine ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.succ_pos n),atI,?_⟩
        intro b same
        simp [terminator,← same i (Nat.le_refl _) (Nat.le_refl _),atI]
      · simp [terminator,atI,zero] at h
        obtain ⟨lo,hi,nul,rest⟩ := ih h
        have le := Nat.le_of_succ_le lo
        refine ⟨le,by rwa [Nat.succ_add] at hi,nul,?_⟩
        intro b same
        simp [terminator,← same i (Nat.le_refl _) le,atI,zero]
        exact rest b (fun k l u => same k (Nat.le_of_succ_le l) u)

theorem cstring_sound {a : Bytes} {i stop : Nat} {s : Octets} (h : cstring a i stop = some s) :
    i+s.length < stop ∧ stop ≤ a.size ∧ stop < 2^64 ∧ a[i+s.length]? = some 0 ∧
    s = (a.extract i (i+s.length)).toList ∧
    ∀ b : Bytes, stop ≤ b.size → Agrees a b i (s.length+1) → cstring b i stop = some s := by
  unfold cstring at h
  split at h
  next ok =>
    obtain ⟨lt,le,small⟩ := ok
    cases term : terminator a i (stop-i) with
    | none => simp [term] at h
    | some j =>
      obtain ⟨lo,hi,nul,rest⟩ := terminator_sound term
      cases get : slice a i (j-i) with
      | none => simp [term,get] at h
      | some xs =>
        simp [term,get] at h
        subst s
        obtain ⟨_,_,len,eq,window⟩ := slice_sound get
        have size : xs.toList.length = j-i := len
        have endEq : i+xs.toList.length = j := by rw [size,Nat.add_sub_of_le lo]
        rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at hi
        rw [endEq]
        refine ⟨hi,le,small,nul,?_,?_⟩
        · rw [eq,Nat.add_sub_of_le lo]
        · intro b hb same
          have t := rest b (fun k l u => same k l
            (by rw [← Nat.add_assoc,endEq]; exact Nat.lt_succ_of_le u))
          have r := window b (by rw [Nat.add_sub_of_le lo]; exact Nat.le_trans (Nat.le_of_lt hi) hb)
            (fun k l u => same k l (by rw [size,← Nat.add_assoc]; exact Nat.lt_succ_of_lt u))
          simp [cstring,lt,hb,small,t,r]
  next => contradiction

end Bytes
end Oath.X64
