import Oath.Wasm.Linear.Flow
import Oath.Wasm.Linear.Bytes

namespace Oath.Wasm.Structural.Linear
set_option backward.match.sparseCases false

-- A zero offset is still encoded explicitly. No alignment promise is
-- made for a caller's view or for a field following a packed byte array.
def loadOp (k : Lane) (off : Nat) : Instr := .access k.load ⟨0,off⟩
def storeOp (k : Lane) (off : Nat) : Instr := .access k.store ⟨0,off⟩

def spChange (op n : Nat) : Seq :=
  [(.globalGet 0,[]),(i64 n,[.i64]),(.numeric op,[.i64,.i64]),(.globalSet 0,[.i64])]

def pointer (offset : Nat) (ts : Types := []) : Seq :=
  [(.globalGet 0,ts),(i64 offset,.i64::ts),(.numeric 0x7c,.i64::.i64::ts),(.numeric 0xa7,.i64::ts)]

def address (base : Option Nat) (ix : Nat) (k : Lane) : Seq :=
  [(base.elim (.globalGet 0) Instr.localGet,[]),(.localGet ix,[.i64]),
   (i64 k.bytes,[.i64,.i64]),(.numeric 0x7e,[.i64,.i64,.i64]),
   (.numeric 0x7c,[.i64,.i64]),(.numeric 0xa7,[.i64])]

def copyOps (a b n : Nat) : Seq :=
  pointer a ++ pointer b [.i32] ++ [(.int32 n,[.i32,.i32]),(.memoryCopy,[.i32,.i32,.i32])]

def save (off src : Nat) (k : Lane) : Seq :=
  [(.globalGet 0,[]),(.numeric 0xa7,[.i64]),(.localGet src,[.i32]),(storeOp k off,[.i64,.i32])]

def Has (c : Site) (ls : Locals) (i a : Nat) :=
  c.ty i = some .i64 ∧ c.get ls i = some (raw a)

variable {c : Site} {ls : Locals} {r : Ram} {xs : Stack} {a b n z i off : Nat} {u : Memory}

theorem mem_cap (m : Memory) : m.size ≤ 2^32 :=
  Nat.mul_le_mul_left pageSize (Nat.le_trans m.bounded m.capped)

theorem widen32 (h : a ≤ 2^32) : a < 2^64 := Nat.lt_of_le_of_lt h (by decide)

theorem raw_bits (h : a < 2^64) : (raw a).bits = a := Nat.mod_eq_of_lt h
theorem flag_bits (h : a < 2^32) : (flag a).bits = a := Nat.mod_eq_of_lt h

namespace Flow
theorem sp :
    Flow c r ls xs [(.globalGet 0,types xs)] r ls (raw r.sp::xs) := by
  apply pure
  intro fs rest env
  change Cursor.perform ⟨r.install c.m,result,c.frame ls rest xs,fs⟩ (.globalGet 0) = _
  delta Cursor.perform effect
  dsimp only [Ram.install]
  rw [env.global]; rfl

theorem setSP :
    Flow c r ls [raw a] [(.globalSet 0,[.i64])] {r with sp := a} ls [] := by
  refine one (fun e => e.memory rfl rfl) ?_
  intro fs rest env
  change Cursor.perform ⟨r.install c.m,result,c.frame ls rest [raw a],fs⟩ (.globalSet 0) = _
  delta Cursor.perform effect
  dsimp only [Ram.install,Instance.setGlobal]
  rw [env.global]; rfl

theorem add (h : a+b < 2^64) :
    Flow c r ls (raw b::raw a::xs) [(.numeric 0x7c,.i64::.i64::types xs)] r ls (raw (a+b)::xs) := by
  apply two (z := a+b) rfl
  rw [raw_bits (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h),
      raw_bits (Nat.lt_of_le_of_lt (Nat.le_add_left ..) h)]
  rfl

theorem allocate (le : n ≤ r.sp) (h : r.sp < 2^64) :
    Flow c r ls [] (spChange 0x7d n) {r with sp := r.sp-n} ls [] := by
  have lt := Nat.lt_of_le_of_lt le h
  have sub : Flow c r ls [raw n,raw r.sp] [(.numeric 0x7d,[.i64,.i64])] r ls [raw (r.sp-n)] := by
    have small := Nat.lt_of_le_of_lt (Nat.sub_le r.sp n) h
    have eq : raw (2^64+r.sp-n) = raw (r.sp-n) := by
      simp only [raw,word,Val.width,Nat.add_sub_assoc le,Nat.add_mod_left]
    rw [← eq]
    apply two (z := 2^64+r.sp-n) rfl
    rw [raw_bits h,raw_bits lt]; rfl
  exact ((sp.seq (lit lt)).seq sub).seq setSP

theorem release (h : r.sp+n < 2^64) :
    Flow c r ls [] (spChange 0x7c n) {r with sp := r.sp+n} ls [] :=
  ((sp.seq (lit (Nat.lt_of_le_of_lt (Nat.le_add_left ..) h))).seq (add h)).seq setSP

theorem ptr (h : r.sp+off < 2^32) :
    Flow c r ls xs (pointer off (types xs)) r ls (flag (r.sp+off)::xs) := by
  have big := widen32 (Nat.le_of_lt h)
  exact ((sp.seq (lit (Nat.lt_of_le_of_lt (Nat.le_add_left ..) big))).seq (add big)).seq (wrap big)

theorem index {base : Option Nat} {j : Nat} {k : Lane}
    (start : match base with | none => a = r.sp | some x => Has c ls x a)
    (ix : Has c ls j i) (h : a+k.bytes*i < 2^32) :
    Flow c r ls [] (address base j k) r ls [flag (a+k.bytes*i)] := by
  have fst : Flow c r ls [] [(base.elim (.globalGet 0) Instr.localGet,[])] r ls [raw a] := by
    cases base with
    | none => cases start; exact sp
    | some j => exact get start.1 start.2
  have big := widen32 (Nat.le_of_lt h)
  have m := Nat.lt_of_le_of_lt (Nat.le_add_left ..) big
  have lt : k.bytes < 2^64 := by cases k <;> decide
  have hi : i < 2^64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left i k.positive) m
  have mul : Flow c r ls [raw k.bytes,raw i,raw a] [(.numeric 0x7e,[.i64,.i64,.i64])]
      r ls [raw (k.bytes*i),raw a] := by
    apply two (z := k.bytes*i) rfl
    rw [raw_bits hi,raw_bits lt,Nat.mul_comm k.bytes i]; rfl
  exact ((((fst.seq (get ix.1 ix.2)).seq (lit lt)).seq mul).seq (add big)).seq (wrap big)

theorem load {k : Lane} (h : r.mem.load (a+off) k.bytes = some z) :
    Flow c r ls [flag a] [(loadOp k off,[.i32])] r ls [raw z] := by
  have ha := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right a off)
    (Nat.lt_add_of_pos_right k.positive)) (Nat.le_trans (Memory.load_bound h) (mem_cap r.mem))
  apply pure
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [flag a],fs⟩
  have eq : cur.perform (loadOp k off) =
      cur.access ⟨[.i32],[.i64]⟩ r.mem k.load ⟨0,off⟩ [flag a] := by cases k <;> rfl
  change cur.perform (loadOp k off) = _
  have size : 2^scalarAlign k.load = k.bytes := by cases k <;> rfl
  rw [eq]
  delta Cursor.access
  rw [ite_eq_left (show k.load < 0x36 by cases k <;> decide)]
  have hit : r.mem.load ((flag a).bits+off) (2^scalarAlign k.load) = some z := by
    rw [flag_bits ha,size,h]
  change (do
    let some x := r.mem.load ((flag a).bits+off) (2^scalarAlign k.load) | return cur.fault .memory
    let sgn := [0x2c,0x2e,0x30,0x32,0x34].contains k.load
    let t := accessType k.load
    return ← cur.emit ⟨[.i32],[.i64]⟩ [word t (V128.widen t.width (8*(2^scalarAlign k.load)) x sgn)]) = _
  rw [hit]
  cases k <;> rfl

theorem store {k : Lane} (small : z < 2^64)
    (h : r.mem.store (a+off) k.bytes z = some u) :
    Flow c r ls [raw z,flag a] [(storeOp k off,[.i64,.i32])] {r with mem := u} ls [] := by
  obtain ⟨bound,pages,lim⟩ := Memory.replace_bound h
  have ha := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right a off)
    (Nat.lt_add_of_pos_right k.positive)) (Nat.le_trans bound (mem_cap r.mem))
  apply one (fun e => e.memory pages lim)
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [raw z,flag a],fs⟩
  change cur.perform (storeOp k off) = _
  have eq : cur.perform (storeOp k off) = cur.commit ⟨[.i64,.i32],[]⟩
      (r.mem.store ((flag a).bits+off) k.bytes (raw z).bits) := by cases k <;> rfl
  rw [eq,flag_bits ha,raw_bits small,h]; rfl

theorem saveWord {k : Lane} (src : Has c ls i z) (small : z < 2^64)
    (h : r.mem.store (r.sp+off) k.bytes z = some u) :
    Flow c r ls [] (save off i k) {r with mem := u} ls [] := by
  have ha := Nat.le_trans (Nat.le_add_right r.sp off)
    (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Memory.replace_bound h).1 (mem_cap r.mem)))
  exact ((sp.seq (wrap (widen32 ha))).seq (get src.1 src.2)).seq (store small h)

theorem const32 (lt : n < 2^32) :
    Flow c r ls xs [(.int32 n,types xs)] r ls (flag n::xs) := by
  apply pure
  intro fs rest _
  have eq : intWord .i32 n = flag n := by
    change word .i32 ((n : Int) % ((2^32 : Nat) : Int)).toNat = _
    rw [← Int.natCast_emod,Int.toNat_natCast,Nat.mod_eq_of_lt lt]; rfl
  change some (Wasm.Plan.tick (r.run c ls fs rest (intWord .i32 n::xs))) = _
  rw [eq]

theorem copy (pos : 0 < n) (lt : n < 2^32)
    (h : r.mem.copy (r.sp+a) (r.sp+b) n = some u) :
    Flow c r ls [] (copyOps a b n) {r with mem := u} ls [] := by
  obtain ⟨src,dst⟩ := Memory.copy_bounds h
  have ha := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (Nat.le_trans dst (mem_cap _))
  have hb := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (Nat.le_trans src (mem_cap _))
  have patch := (copied h).toPatch
  refine ((ptr ha).seq (ptr hb)).seq ((const32 lt).seq ?_)
  apply one (fun e => e.memory patch.pages patch.limit)
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [flag n,flag (r.sp+b),flag (r.sp+a)],fs⟩
  change cur.commit ⟨[.i32,.i32,.i32],[]⟩
    (r.mem.copy (flag (r.sp+a)).bits (flag (r.sp+b)).bits (flag n).bits) = _
  rw [flag_bits ha,flag_bits hb,flag_bits lt,h]; rfl

end Flow
end Oath.Wasm.Structural.Linear
