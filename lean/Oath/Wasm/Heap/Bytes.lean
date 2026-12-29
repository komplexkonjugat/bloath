import Oath.Wasm.Heap.Layout

namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR.Generic (Datum putWord sliceWord)
set_option backward.match.sparseCases false

def storeByte (p z : Nat) : Seq :=
  [(.int32 p,[]),(i64 z,[.i32]),(storeOp .byte 0,[.i64,.i32])]

-- Each constant has a fixed address. Initialize its bytes in place at
-- StrConst, including embedded zeroes, independently of the caller.
def install : Nat → Bytes → Seq
  | _,[] => []
  | p,z::zs => storeByte p z ++ install (p+1) zs

def wrap32 (ts : Types := []) : Seq := [(.numeric 0xa7,.i64::ts)]
def set (i : Nat) : Seq := [(.localSet i,[.i64])]
def binary (x y : Atom) (op : Nat) (ts : Types := []) :=
  x.read ts ++ y.read (.i64::ts) ++ [(.numeric op,.i64::.i64::ts)]
def minimum (x y : Atom) :=
  x.read ++ y.read [.i64] ++ binary x y 0x54 [.i64,.i64] ++
  [(.select none,[.i32,.i64,.i64])]
def minusOne (n : Atom) := binary n (.lit 1) 0x7d
def byteAddress (p i : Atom) := binary p i 0x7c ++ wrap32
def loadByte (p i : Atom) := byteAddress p i ++ [(loadOp .byte 0,[.i32])]
def saveByte (p i z : Atom) := byteAddress p i ++ z.read [.i32] ++ [(storeOp .byte 0,[.i64,.i32])]
def fill (p z n : Atom) :=
  p.read ++ wrap32 ++ z.read [.i32] ++ wrap32 [.i32] ++ n.read [.i32,.i32] ++
    wrap32 [.i32,.i32] ++ [(.memoryFill,[.i32,.i32,.i32])]

variable {c : Site} {ls : Locals} {r : Ram} {m u : Memory} {xs : Stack}
  {top p i k n z : Nat} {x y w : Atom} {a : Nat → Datum}

theorem smallByte (h : z < 256) : z < 2^64 := Nat.lt_trans h (by decide)

theorem static_bytes {bs : Bytes} (small : bs.all (· < 256)) (bound : p+bs.length ≤ r.mem.size) :
    ∃ u, Flow c r ls [] (install p bs) {r with mem := u} ls [] ∧ Patch r.mem u p bs.length ∧
      Cells u p .byte bs.length (sliceWord bs) := by
  induction bs generalizing r p with
  | nil => exact ⟨_,.nil,.refl ..,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | cons z zs ih =>
    have size : p+1+zs.length ≤ r.mem.size := by
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at bound; exact bound
    obtain ⟨lt,rest⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ small)
    have byte : z < 256 := of_decide_eq_true lt
    have dest := Nat.le_trans (Nat.le_add_right ..) size
    obtain ⟨v,h⟩ := can_store dest z
    have first : Flow c r ls [] (storeByte p z) {r with mem := v} ls [] :=
      ((Flow.const32 (Nat.le_trans dest (mem_cap _))).seq (Flow.lit (smallByte byte))).seq
        (Flow.store (k := .byte) (off := 0) (smallByte byte) h)
    have patch := replaced h
    obtain ⟨u,last,more,cells⟩ := ih (r := {r with mem := v}) rest (p := p+1) (by
      change _ ≤ v.size; unfold Memory.size; rw [patch.pages]; exact size)
    refine ⟨_,first.seq last,(patch.extend (Nat.le_refl _) ?_).trans
      (more.extend (Nat.le_succ _) ?_),?_⟩
    · rw [List.length_cons]; exact Nat.add_le_add_left (Nat.succ_pos _) _
    · rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]; exact Nat.le_refl _
    · intro j hj
      change u.load (p+1*j) 1 = _ ∧ _
      rw [Nat.one_mul]
      cases j with
      | zero => exact ⟨more.load (stored h byte) (.inl (Nat.le_refl _)),byte⟩
      | succ j =>
        have a := cells j (Nat.lt_of_succ_lt_succ hj)
        change u.load (p+1+1*j) 1 = _ ∧ _ at a
        rw [Nat.one_mul,Nat.add_right_comm, Nat.add_assoc] at a
        exact a

theorem Known.add (a : Known c ls top x p) (b : Known c ls top y i) (hi : p+i < 2^64) :
    Flow c r ls xs (binary x y 0x7c (types xs)) r ls (raw (p+i)::xs) :=
  (a.read.seq b.read).seq (.add hi)

theorem Known.ge (a : Known c ls top x p) (b : Known c ls top y i) :
    Flow c r ls [] (binary x y 0x5a) r ls [flag (decide (p ≥ i)).toNat] := by
  refine (a.read.seq b.read).seq (Flow.two (z := (decide (p ≥ i)).toNat) rfl ?_)
  rw [raw_bits a.1,raw_bits b.1]; rfl

theorem Known.min (a : Known c ls top x p) (b : Known c ls top y i) :
    Flow c r ls [] (minimum x y) r ls [raw (min p i)] := by
  have lt : Flow c r ls [raw i,raw p] (binary x y 0x54 [.i64,.i64]) r ls
      [flag (decide (p < i)).toNat,raw i,raw p] := by
    refine (a.read.seq b.read).seq (Flow.two (z := (decide (p < i)).toNat) rfl ?_)
    rw [raw_bits a.1,raw_bits b.1]; rfl
  refine ((a.read.seq b.read).seq lt).seq (Flow.pure ?_)
  intro fs rest _
  by_cases h : p < i
  · rw [decide_eq_true h,Nat.min_eq_left (Nat.le_of_lt h)]; rfl
  · rw [decide_eq_false h,Nat.min_eq_right (Nat.le_of_not_lt h)]; rfl

theorem Known.sub (a : Known c ls top x n) (pos : 0 < n) :
    Flow c r ls [] (minusOne x) r ls [raw (n-1)] := by
  have eq : raw (2^64+n-1) = raw (n-1) := by
    simp only [raw,word,Val.width,Nat.add_sub_assoc pos,Nat.add_mod_left]
  rw [← eq]
  refine (a.read.seq (Flow.lit (by decide : 1 < 2^64))).seq (Flow.two (z := 2^64+n-1) rfl ?_)
  rw [raw_bits a.1]; rfl

theorem Known.load (b : Known c ls top x p) (idx : Known c ls top y i)
    (hit : r.mem.load (p+i) 1 = some z) :
    Flow c r ls [] (loadByte x y) r ls [raw z] := by
  have hi := widen32 (Nat.le_of_lt (Nat.le_trans (Memory.load_bound hit) (mem_cap _) : p+i < 2^32))
  exact ((b.add idx hi).seq (.wrap hi)).seq (Flow.load (k := .byte) (off := 0) hit)

theorem Known.store (b : Known c ls top x p) (idx : Known c ls top y i) (val : Known c ls top w z)
    (hit : r.mem.store (p+i) 1 z = some u) :
    Flow c r ls [] (saveByte x y w) {r with mem := u} ls [] := by
  have hi := widen32 (Nat.le_of_lt (Nat.le_trans (Memory.replace_bound hit).1 (mem_cap _) : p+i < 2^32))
  exact (((b.add idx hi).seq (.wrap hi)).seq val.read).seq (Flow.store (k := .byte) (off := 0) val.1 hit)

theorem fill_bytes (b : Known c ls top x p) (val : Known c ls top w z)
    (len : Known c ls top y n) (region : Region p n) (lt : z < 256) (room : heapStop ≤ r.mem.size) :
    ∃ u, Flow c r ls [] (fill x w y) {r with mem := u} ls [] ∧ Patch r.mem u heapStart heapBytes ∧
      Content u p n (fun _ => .word z) := by
  have hi := Nat.le_trans region.2.2 room
  have can : ∃ u, r.mem.fill p z n = some u := by
    unfold Memory.fill Memory.replace; rw [ite_eq_left hi]; exact ⟨_,rfl⟩
  obtain ⟨u,h⟩ := can
  have patch := replaced h
  refine ⟨u,(((((b.read.seq (.wrap b.1)).seq val.read).seq (.wrap val.1)).seq
    len.read).seq (.wrap len.1)).seq ?_,patch.extend region.1 region.2.2,?_⟩
  · refine Flow.one (fun e => e.memory patch.pages patch.limit) ?_
    intro fs rest _
    let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [flag n,flag z,flag p],fs⟩
    change cur.commit ⟨[.i32,.i32,.i32],[]⟩
      (r.mem.fill (flag p).bits (flag z).bits (flag n).bits) = _
    rw [flag_bits region.ptr,flag_bits (Nat.lt_trans lt (by decide)),flag_bits region.count,h]; rfl
  · intro j hj
    refine ⟨z,rfl,lt,loaded ?_ ?_ lt⟩
    · unfold Memory.size; rw [patch.pages,Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hj _) hi
    · intro q
      have zero : q.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ q.isLt)
      rw [zero,Nat.add_zero,Nat.pow_zero,Nat.div_one]
      exact Memory.replace_inside h ⟨j,hj⟩

theorem Content.take (h : Content m p n a) (le : k ≤ n) : Content m p k a :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi le)

theorem Content.move {q : Nat} (h : Content m p n a) (cp : Copy m u q p k)
    (bound : q+k ≤ m.size) (le : n ≤ k) : Content u q n a := by
  intro i hi
  obtain ⟨z,eq,lt,hit⟩ := h i hi
  exact ⟨z,eq,lt,cp.load bound (Nat.le_trans hi le) hit⟩

theorem Content.store {l : Nat} (h : Content m p n a) (span : ∀ j, j < l → j ≠ i → j < n)
    (lt : z < 256) (hit : m.store (p+i) 1 z = some u) : Content u p l (putWord a i z) := by
  intro j hj
  unfold putWord
  by_cases eq : j = i
  · subst j; rw [ite_eq_left rfl]; exact ⟨z,rfl,lt,stored hit lt⟩
  rw [ite_eq_right eq]
  obtain ⟨v,e,small,load⟩ := h j (span _ hj eq)
  refine ⟨v,e,small,(replaced hit).load load ?_⟩
  rcases Nat.lt_or_gt_of_ne eq with l|l
  · left; rw [Nat.add_assoc]; exact Nat.add_le_add_left l _
  · right; rw [Nat.add_assoc]; exact Nat.add_le_add_left l _

end Oath.Wasm.Structural.Heap
