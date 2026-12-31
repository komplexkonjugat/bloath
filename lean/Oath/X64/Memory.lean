import Oath.X64.Decode

namespace Oath.X64
set_option backward.match.sparseCases false

structure Cell where
  byte : UInt8
  r : Bool
  w : Bool
  x : Bool

structure ByteMap where
  cell : Nat → Option Cell

namespace ByteMap

def empty : ByteMap := ⟨fun _ => none⟩

-- A consumer can overlay a finite region (including execute-only code).
-- Out-of-range positions and gaps retain their previous mappedness.
def install (m : ByteMap) (base : Nat) (bs : Bytes) (r w x : Bool) : ByteMap :=
  ⟨fun p => if base ≤ p && p < base+bs.size && p < 2^64 then
    bs[p-base]?.map fun v => ⟨v,r,w,x⟩ else m.cell p⟩

def writable (c : Cell) := c.w && !c.x

def covers (m : ByteMap) (allow : Cell → Bool) (a n : Nat) :=
  [1,2,4,8].contains n && a+n ≤ 2^64 &&
    (List.range n).all (fun k => (m.cell (a+k)).any allow)

theorem permitted (h : covers m allow a n = true) (lt : k < n) :
    a+n ≤ 2^64 ∧ ∃ c, m.cell (a+k) = some c ∧ allow c = true := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp size).2,?_⟩
  have ok := List.all_eq_true.mp all k (List.mem_range.mpr lt)
  cases atK : m.cell (a+k) with
  | none => rw [atK] at ok; contradiction
  | some c => rw [atK] at ok; exact ⟨_,rfl,ok⟩

def gather (m : ByteMap) (p : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let c ← m.cell p
    return c.byte.toNat + 256*(← gather m (p+1) n)

def load (m : ByteMap) (a n : Nat) : Option Nat :=
  if m.covers Cell.r a n then m.gather a n else none

def store (m : ByteMap) (a n v : Nat) : Option ByteMap :=
  if m.covers writable a n then
    some ⟨fun p => if a ≤ p ∧ p < a+n then
      (m.cell p).map (fun c => {c with byte := (v / 256^(p-a)).toUInt8})
    else m.cell p⟩
  else none

theorem load_allowed (h : load m a n = some v) (lt : k < n) :
    a+n ≤ 2^64 ∧ ∃ c, m.cell (a+k) = some c ∧ c.r = true := by
  unfold load at h
  split at h
  · next ok => exact permitted ok lt
  · contradiction

theorem denied {m : ByteMap} (lt : k < n) (no : (m.cell (a+k)).any allow = false) :
    m.covers allow a n = false := by
  cases ok : m.covers allow a n with
  | false => rfl
  | true =>
    obtain ⟨_,c,hit,can⟩ := permitted ok lt
    rw [hit] at no
    exact False.elim (Bool.false_ne_true (no.symm.trans can))

theorem store_byte (h : store m a n v = some out) (lt : k < n) :
    a+n ≤ 2^64 ∧ ∃ c, m.cell (a+k) = some c ∧ c.w = true ∧ c.x = false ∧
      out.cell (a+k) = some {c with byte := (v / 256^k).toUInt8} := by
  unfold store at h
  split at h
  · next ok =>
    cases h
    obtain ⟨endOk,c,hit,can⟩ := permitted ok lt
    rw [writable,Bool.and_eq_true,Bool.not_eq_true'] at can
    refine ⟨endOk,c,hit,can.1,can.2,?_⟩
    dsimp only
    rw [ite_eq_left ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt a⟩,hit,Nat.add_sub_cancel_left]
    rfl
  · contradiction

theorem store_frame (h : store m a n v = some out) (apart : ¬ (a ≤ p ∧ p < a+n)) :
    out.cell p = m.cell p := by
  unfold store at h
  split at h
  · cases h; exact ite_eq_right apart
  · contradiction

theorem store_code (h : store m a n v = some out) (atPC : m.cell p = some c)
    (exec : c.x = true) : out.cell p = some c := by
  rw [← atPC]
  apply store_frame h
  rintro ⟨lo,hi⟩
  have lt : p-a < n := Nat.lt_of_add_lt_add_left (by rwa [Nat.add_sub_of_le lo])
  obtain ⟨_,cell,found,_,no,_⟩ := store_byte h lt
  rw [Nat.add_sub_of_le lo,atPC] at found
  cases found
  rw [exec] at no
  contradiction

def fetchByte (m : ByteMap) (p : Nat) : Option UInt8 := do
  let c ← m.cell p
  guard (p < 2^64 && c.x && !c.w)
  return c.byte

-- Do not demand padding at the end of a mapping. The first inaccessible
-- byte ends the available window, even if a later page is executable.
def window (m : ByteMap) (pc : Nat) : Nat → Octets
  | 0 => []
  | n+1 =>
    match m.fetchByte pc with
    | none => []
    | some b => b :: window m (pc+1) n

def fetch (m : ByteMap) (pc : Nat) := decode (m.window pc 15)

theorem no_fetch {m : ByteMap} (h : (m.cell pc).any Cell.x = false) :
    m.fetch pc = none := by
  have miss : m.fetchByte pc = none := by
    cases hit : m.cell pc with
    | none => rw [fetchByte,hit]; rfl
    | some c =>
      rw [hit] at h
      change c.x = false at h
      rw [fetchByte,hit]
      change (do guard (pc < 2^64 && c.x && !c.w); pure c.byte : Option UInt8) = none
      rw [h,Bool.and_false,Bool.false_and]
      rfl
  rw [fetch,window,miss]
  rfl

def Executable (m : ByteMap) (pc : Nat) : Octets → Prop
  | [] => True
  | x::xs => (∃ c, m.cell pc = some c ∧ pc < 2^64 ∧ c.x = true ∧ c.w = false ∧ c.byte = x) ∧
      Executable m (pc+1) xs

theorem window_exec {m : ByteMap} (h : m.window pc n = xs ++ rest) :
    m.Executable pc xs := by
  induction xs generalizing n pc with
  | nil => exact True.intro
  | cons x xs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [window] at h
      cases got : m.fetchByte pc with
      | none => rw [got] at h; contradiction
      | some b =>
        rw [got,List.cons_append] at h
        obtain ⟨rfl,tail⟩ := List.cons.inj h
        refine ⟨?_,ih tail⟩
        obtain ⟨c,hit,ok⟩ := Option.bind_eq_some_iff.mp got
        simp only [guard] at ok
        split at ok
        · next can =>
          cases ok
          simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at can
          exact ⟨c,hit,can.1.1,can.1.2,can.2,rfl⟩
        · contradiction

theorem fetch_exec {m : ByteMap} (h : m.fetch pc = some i) :
    m.Executable pc (encode i) := by
  obtain ⟨⟨j,rest⟩,read,rfl⟩ := Option.map_eq_some_iff.mp h
  exact window_exec (readInst_exact read)

end ByteMap
end Oath.X64
