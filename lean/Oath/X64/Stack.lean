import Oath.X64.VectorStep

/- The stack grows toward smaller addresses. Addresses and exclusive
   ends are computed in Nat; no wrapped machine address is admitted. -/
namespace Oath.X64
set_option backward.match.sparseCases false

structure Area where
  base : Nat
  size : Nat

namespace Area

def Has (a : Area) (p : Nat) := a.base ≤ p ∧ p < a.base+a.size

def separate (a b : Area) : Bool :=
  a.size == 0 || b.size == 0 || a.base+a.size ≤ b.base || b.base+b.size ≤ a.base

theorem excluded {a b : Area} (sep : a.separate b = true) (atA : a.Has p) : ¬ b.Has p := by
  intro atB
  simp only [separate,Bool.or_eq_true,Nat.beq_eq_true_eq,decide_eq_true_eq] at sep
  rcases sep with ((empty|empty)|left)|right
  · rw [Has,empty] at atA; exact Nat.not_lt_of_le atA.1 atA.2
  · rw [Has,empty] at atB; exact Nat.not_lt_of_le atB.1 atB.2
  · exact Nat.not_lt_of_le (Nat.le_trans left atB.1) atA.2
  · exact Nat.not_lt_of_le (Nat.le_trans right atA.1) atB.2

-- Stop at the first missing byte without materializing a list as long
-- as the declared slice or stack reservation.
private def scan (base : Nat) (m : ByteMap) (allow : Cell → Bool) : Nat → Bool
  | 0 => true
  | n+1 => (m.cell (base+n)).any allow && scan base m allow n

def accessible (a : Area) (m : ByteMap) (allow : Cell → Bool) :=
  scan a.base m allow a.size

theorem access_iff {a : Area} {m : ByteMap} :
    a.accessible m allow = true ↔ ∀ p, a.Has p → (m.cell p).any allow = true := by
  rcases a with ⟨base,n⟩
  simp only [accessible,Has]
  induction n with
  | zero =>
    exact ⟨fun _ _ h => False.elim (Nat.not_lt_of_le h.1 h.2),fun _ => rfl⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true,ih,Nat.add_succ]
    constructor
    · rintro ⟨last,rest⟩ p ⟨lo,hi⟩
      rcases Nat.lt_or_ge p (base+n) with lt|ge
      · exact rest p ⟨lo,lt⟩
      · rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) ge]; exact last
    · intro all
      exact ⟨all _ ⟨Nat.le_add_right ..,Nat.lt_succ_self _⟩,
        fun p h => all p ⟨h.1,Nat.lt_succ_of_lt h.2⟩⟩

end Area

/-- Linux slice ABI: pointer and element count in successive integer
    slots. The stride comes from the type of the exported parameter. -/
structure Slice where
  base : Nat
  count : Nat
  stride : Nat

namespace Slice

def bytes (s : Slice) : Area := ⟨s.base,s.count*s.stride⟩

-- These are the descriptor checks emitted before indexing. Even an
-- exclusive end of exactly 2^64 produces carry in the address addition.
def shape (s : Slice) :=
  0 < s.stride && s.count < 2^48 && (s.count == 0 || 0 < s.base) &&
    s.base+s.count*s.stride < 2^64

-- Separation and readable backing storage are caller obligations.
def domain (s : Slice) (stack tls : Area) :=
  s.shape && s.bytes.separate stack && s.bytes.separate tls

def readable (s : Slice) (m : ByteMap) := s.bytes.accessible m Cell.r

theorem bounds {s : Slice} (ok : s.domain stack tls = true) :
    0 < s.stride ∧ s.count < 2^48 ∧ (s.count = 0 ∨ 0 < s.base) ∧
      s.base+s.count*s.stride < 2^64 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simp only [shape,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq_true_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem non_overlap {s : Slice} (ok : s.domain stack tls = true) (member : s.bytes.Has p) :
    ¬ stack.Has p ∧ ¬ tls.Has p := by
  obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨Area.excluded (Bool.and_eq_true_iff.mp h).2 member,Area.excluded t member⟩

theorem element {s : Slice} (ok : s.domain stack tls = true) (ix : i < s.count)
    (byte : k < s.stride) :
    let p := s.base+i*s.stride+k
    p < 2^64 ∧ s.bytes.Has p ∧ ¬ stack.Has p ∧ ¬ tls.Has p := by
  have lt : i*s.stride+k < s.count*s.stride := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right s.stride ix)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left byte _
  have hit : s.bytes.Has (s.base+i*s.stride+k) := by
    rw [Nat.add_assoc]
    exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩
  exact ⟨Nat.lt_trans hit.2 (bounds ok).2.2.2,hit,non_overlap ok hit⟩

end Slice

namespace Probe

abbrev page := 4096
def frame (top n : Nat) : Area := ⟨top-n,n⟩
def rw (c : Cell) := c.r && ByteMap.writable c
def Writable (m : ByteMap) (top n : Nat) :=
  ∀ p, top-n ≤ p → p < top → (m.cell p).any rw = true

-- One iteration of the LLVM loop subtracts 4096 and stores a zero
-- qword at the new RSP. Unrolled sequences have the same store order.
def loop (m : ByteMap) (top : Nat) : Nat → Option ByteMap
  | 0 => some m
  | pages+1 => do
    guard (page ≤ top)
    let next ← m.store (top-page) 8 0
    loop next (top-page) pages

structure Allocation where
  bottom : Nat
  mem : ByteMap

-- Check the whole reservation, including the unprobed final remainder.
-- Demand this even when the first body instruction will reject the input.
def allocate (m : ByteMap) (top n : Nat) : Option Allocation := do
  guard (top < 2^64 ∧ n ≤ top)
  let out ← loop m top (n/page)
  guard ((frame top n).accessible m rw)
  return ⟨top-n,out⟩

theorem remainder (top n : Nat) :
    top-page*(n/page)-n%page = top-n ∧ n%page < page := by
  rw [Nat.sub_sub,Nat.div_add_mod]
  exact ⟨rfl,Nat.mod_lt _ (by decide)⟩

theorem descending (room : n ≤ top) (lt : i < n/page) :
    top-n ≤ top-page*(i+1) ∧ top-page*(i+1) + page = top-page*i := by
  have h := Nat.le_trans (Nat.mul_le_mul_left page lt) (Nat.mul_div_le n page)
  refine ⟨Nat.sub_le_sub_left h _,?_⟩
  rw [Nat.mul_succ,← Nat.sub_sub]
  apply Nat.sub_add_cancel
  have le := Nat.le_trans h room
  rw [Nat.mul_succ,Nat.add_comm] at le
  exact (Nat.le_sub_iff_add_le (Nat.le_trans (Nat.le_add_left ..) le)).mpr le

private theorem split_loop (ok : loop m top (pages+1) = some out) :
    page ≤ top ∧ ∃ mid, m.store (top-page) 8 0 = some mid ∧
      loop mid (top-page) pages = some out := by
  simp only [loop,guard] at ok
  split at ok
  · next le =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨le,Option.bind_eq_some_iff.mp h⟩
  · contradiction

theorem outside (ok : loop m top pages = some out)
    (apart : p < top-page*pages ∨ top ≤ p) : out.cell p = m.cell p := by
  induction pages generalizing m top with
  | zero => cases ok; rfl
  | succ pages ih =>
    obtain ⟨le,mid,write,tail⟩ := split_loop ok
    rw [Nat.mul_succ,Nat.add_comm,← Nat.sub_sub] at apart
    rw [ih tail (apart.imp_right fun h => Nat.le_trans (Nat.sub_le ..) h)]
    apply ByteMap.store_frame write
    rintro ⟨lo,hi⟩
    rcases apart with below|above
    · exact Nat.not_lt_of_le (Nat.le_trans (Nat.sub_le ..) lo) below
    · have last : top-page+8 ≤ top :=
        Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ page) _) (Nat.le_of_eq (Nat.sub_add_cancel le))
      exact Nat.not_lt_of_le (Nat.le_trans last above) hi

theorem touched (ok : loop m top pages = some out) (lt : i < pages) (byte : k < 8) :
    ∃ c, out.cell (top-page*(i+1)+k) = some c ∧ c.byte = 0 ∧ c.w = true ∧ c.x = false := by
  induction pages generalizing m top i with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ pages ih =>
    obtain ⟨_,mid,write,tail⟩ := split_loop ok
    cases i with
    | zero =>
      rw [Nat.mul_one,outside tail (.inr (Nat.le_add_right ..))]
      obtain ⟨_,c,_,w,x,hit⟩ := ByteMap.store_byte write byte
      refine ⟨_,hit,?_,w,x⟩
      dsimp only
      rw [Nat.zero_div]; rfl
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (page*(i+1)),← Nat.sub_sub]
      exact ih tail (Nat.lt_of_succ_lt_succ lt)

private theorem store_ready {m : ByteMap} (bound : a+8 ≤ 2^64)
    (access : ∀ k, k < 8 → (m.cell (a+k)).any rw = true) :
    ∃ mid, m.store a 8 0 = some mid := by
  have permit : m.covers ByteMap.writable a 8 = true := by
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      decide_eq_true bound⟩,List.all_eq_true.mpr ?_⟩
    intro k hk
    have hit := access k (List.mem_range.mp hk)
    cases atK : m.cell (a+k) with
    | none => rw [atK] at hit; exact False.elim (Bool.false_ne_true hit)
    | some c => rw [atK] at hit; exact (Bool.and_eq_true_iff.mp hit).2
  rw [ByteMap.store,ite_eq_left permit]; exact ⟨_,rfl⟩

theorem loop_total (limit : top < 2^64) (room : page*pages ≤ top)
    (can : Writable m top (page*pages)) : ∃ out, loop m top pages = some out := by
  induction pages generalizing top m with
  | zero => exact ⟨m,rfl⟩
  | succ pages ih =>
    rw [Nat.mul_succ,Nat.add_comm] at room
    have le : page ≤ top := Nat.le_trans (Nat.le_add_right ..) room
    have last : top-page+8 ≤ top :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ page) _) (Nat.le_of_eq (Nat.sub_add_cancel le))
    have store : ∃ mid, m.store (top-page) 8 0 = some mid := by
      apply store_ready (Nat.le_trans last (Nat.le_of_lt limit))
      intro k hk
      have lo := Nat.sub_le_sub_left (Nat.le_trans (Nat.le_add_left ..)
        (Nat.le_of_eq (Nat.mul_succ page pages).symm) : page ≤ page*pages.succ) top
      exact can (top-page+k) (Nat.le_trans lo (Nat.le_add_right ..))
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) last)
    obtain ⟨mid,write⟩ := store
    have smaller : page*pages ≤ top-page :=
      (Nat.le_sub_iff_add_le le).mpr (Nat.le_trans (Nat.le_of_eq (Nat.add_comm ..)) room)
    have rest : Writable mid (top-page) (page*pages) := by
      intro p lo hi
      rw [ByteMap.store_frame write (fun bad => Nat.not_lt_of_le bad.1 hi)]
      rw [Nat.sub_sub,Nat.add_comm,← Nat.mul_succ] at lo
      exact can p lo (Nat.lt_of_lt_of_le hi (Nat.sub_le ..))
    obtain ⟨out,h⟩ := ih (Nat.lt_of_le_of_lt (Nat.sub_le ..) limit) smaller rest
    refine ⟨out,?_⟩
    rw [loop]
    exact Option.bind_eq_some_iff.mpr ⟨(),ite_eq_left le,
      Option.bind_eq_some_iff.mpr ⟨mid,write,h⟩⟩

private theorem accessible_iff (room : n ≤ top) :
    (frame top n).accessible m rw = true ↔ Writable m top n := by
  rw [Area.access_iff]
  simp only [Area.Has,frame,Nat.sub_add_cancel room,Writable]
  exact ⟨fun h p l u => h p ⟨l,u⟩,fun h p pos => h p pos.1 pos.2⟩

theorem total (limit : top < 2^64) (room : n ≤ top) (can : Writable m top n) :
    ∃ a, allocate m top n = some a := by
  have le := Nat.mul_div_le n page
  have pages := loop_total limit (Nat.le_trans le room)
    (m := m) (fun p l => can p (Nat.le_trans (Nat.sub_le_sub_left le _) l))
  obtain ⟨out,h⟩ := pages
  refine ⟨⟨top-n,out⟩,?_⟩
  simp only [allocate,guard,ite_eq_left (And.intro limit room),bind,Option.bind,h,pure,
    ite_eq_left ((accessible_iff room).mpr can)]

theorem sound (ok : allocate m top n = some a) :
    top < 2^64 ∧ n ≤ top ∧ a.bottom = top-n ∧ a.bottom+n = top ∧
    Writable m top n ∧ loop m top (n/page) = some a.mem := by
  simp only [allocate,guard] at ok
  split at ok
  · next valid =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨out,steps,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next can =>
      cases h
      exact ⟨valid.1,valid.2,rfl,Nat.sub_add_cancel valid.2,(accessible_iff valid.2).mp can,steps⟩
    · contradiction
  · contradiction

theorem unchanged (ok : allocate m top n = some a) (away : ¬ (frame top n).Has p) :
    a.mem.cell p = m.cell p := by
  obtain ⟨_,room,_,_,_,steps⟩ := sound ok
  apply outside steps
  rcases Nat.lt_or_ge p top with below|above
  · left
    have lt : p < top-n := Nat.lt_of_not_ge fun le =>
      away ⟨le,by change p < top-n+n; rwa [Nat.sub_add_cancel room]⟩
    exact Nat.lt_of_lt_of_le lt (Nat.sub_le_sub_left (Nat.mul_div_le ..) _)
  · exact .inr above

theorem caller (ok : allocate m top n = some a) (above : top ≤ p) :
    a.mem.cell p = m.cell p := outside (sound ok).2.2.2.2.2 (.inr above)

theorem immutable (ok : allocate m top n = some a) (atP : m.cell p = some c)
    (ro : c.w = false ∨ c.x = true) : ¬ (frame top n).Has p ∧ a.mem.cell p = some c := by
  have no : ¬ (frame top n).Has p := by
    rintro ⟨lo,hi⟩
    obtain ⟨_,room,_,_,can,_⟩ := sound ok
    change p < top-n+n at hi
    rw [Nat.sub_add_cancel room] at hi
    have hit := can p lo hi
    rw [atP] at hit
    change rw c = true at hit
    have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2)
    rcases ro with w|x
    · exact Bool.false_ne_true (w.symm.trans pair.1)
    · rw [x] at pair; exact Bool.false_ne_true pair.2
  exact ⟨no,(unchanged ok no).trans atP⟩

theorem slice (ok : allocate m top n = some a) {s : Slice}
    (domain : s.domain (frame top n) tls = true) (member : s.bytes.Has p) :
    a.mem.cell p = m.cell p := unchanged ok (Slice.non_overlap domain member).1

end Probe
end Oath.X64
