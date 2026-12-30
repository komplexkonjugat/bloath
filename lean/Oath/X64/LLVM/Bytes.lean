import Oath.X64.LLVM.ISA
import Oath.X64.LLVM.Services

/- The dynamic part of an installation is ordinary readable/writable
   memory. Prove the little-endian reload and frame properties directly
   on ByteMap, including partially overlapping spills. -/
namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value Image)
set_option backward.match.sparseCases false

def RW (m : ByteMap) (p n : Nat) :=
  m.covers Cell.r p n = true ∧ m.covers ByteMap.writable p n = true

theorem keep_rw {m : ByteMap} (st : m.store a n v = some u) (rw : RW m p k) : RW u p k := by
  have kept (test : Cell → Bool) (stable : ∀ (c : Cell) b, test {c with byte := b} = test c)
      (ok : m.covers test p k = true) : u.covers test p k = true := by
    refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1,List.all_eq_true.mpr ?_⟩
    intro i mem
    obtain ⟨_,c,read,valid⟩ := ByteMap.permitted ok (List.mem_range.mp mem)
    unfold ByteMap.store at st
    split at st
    · cases st
      dsimp only
      split <;> simp only [read,Option.map_some,Option.any,stable,valid]
    · contradiction
  exact ⟨kept _ (fun _ _ => rfl) rw.1,kept _ (fun _ _ => rfl) rw.2⟩

theorem same_load {m u : ByteMap}
    (eq : ∀ i, i < k → u.cell (p+i) = m.cell (p+i)) : u.load p k = m.load p k := by
  have covers : u.covers Cell.r p k = m.covers Cell.r p k := by
    unfold ByteMap.covers
    congr 1
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    exact ⟨fun h i lt => by rw [← eq _ (List.mem_range.mp lt)]; exact h i lt,
      fun h i lt => by rw [eq _ (List.mem_range.mp lt)]; exact h i lt⟩
  rw [ByteMap.load,ByteMap.load,covers]
  congr 1
  clear covers
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have tail (i) (lt : i < k) : u.cell (p+1+i) = m.cell (p+1+i) := by
      rw [Nat.add_right_comm, Nat.add_assoc]; exact eq _ (Nat.succ_lt_succ lt)
    have hd : u.cell p = m.cell p := eq 0 (Nat.zero_lt_succ _)
    rw [ByteMap.gather,ByteMap.gather,hd,ih tail]

theorem apart_load {m : ByteMap} (st : m.store a n v = some u)
    (sep : p+k ≤ a ∨ a+n ≤ p) : u.load p k = m.load p k := by
  apply same_load
  intro i lt
  apply ByteMap.store_frame st
  rintro ⟨lo,hi⟩
  rcases sep with left|right
  · exact Nat.not_lt_of_le (Nat.le_trans left lo) (Nat.add_lt_add_left lt p)
  · exact Nat.not_lt_of_le (Nat.le_trans right (Nat.le_add_right ..)) hi

theorem gather_digits {m : ByteMap}
    (digits : ∀ i, i < n → ∃ c, m.cell (a+i) = some c ∧ c.byte.toNat = v/256^i%256) :
    m.gather a n = some (v%256^n) := by
  induction n generalizing a v with
  | zero => rw [Nat.pow_zero,Nat.mod_one]; rfl
  | succ n ih =>
    obtain ⟨c,hit,b⟩ := digits 0 (Nat.zero_lt_succ _)
    have tail (i) (lt : i < n) :
        ∃ c, m.cell (a+1+i) = some c ∧ c.byte.toNat = v/256/256^i%256 := by
      rw [Nat.add_right_comm,Nat.add_assoc,Nat.div_div_eq_div_mul,← Nat.pow_succ']
      exact digits _ (Nat.succ_lt_succ lt)
    rw [Nat.add_zero] at hit
    rw [ByteMap.gather,hit,ih tail]
    simp only [bind,pure,Option.bind,b,Nat.pow_zero,Nat.div_one,Option.some.injEq]
    have lt : v%256 + 256*(v/256%256^n) < 256*256^n := by
      rw [Nat.add_comm]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide : 0 < 256)) _)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.pow_pos (by decide))))
    rw [Nat.pow_succ']
    conv =>
      rhs; lhs
      rw [← Nat.mod_add_div v 256,← Nat.mod_add_div (v/256) (256^n),Nat.mul_add,
        ← Nat.add_assoc,← Nat.mul_assoc]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem write_bytes {m : ByteMap} (rw : RW m p n) (v : Nat) :
    ∃ u, m.store p n v = some u ∧ u.load p n = some (v%256^n) := by
  obtain ⟨u,st⟩ : ∃ u, m.store p n v = some u := by
    rw [ByteMap.store,ite_eq_left rw.2]; exact ⟨_,rfl⟩
  refine ⟨u,st,?_⟩
  rw [ByteMap.load,ite_eq_left (keep_rw st rw).1]
  apply gather_digits
  intro i lt
  obtain ⟨_,_,_,_,_,hit⟩ := ByteMap.store_byte st lt
  exact ⟨_,hit,rfl⟩

structure World where
  image : Image
  start : Machine
  arg : Inputs
  sp : Nat
  tls : Nat
  setjmp : Nat
  parent : Nat
  wire : Nat
  depth : Nat
  upper : Nat
  resume : Nat

def ptr (p : Nat) (i : Int) := Word.wrap 64 (p+i)

def World.addr (b : World) (i : Int) := if i < 0 then ptr b.sp i else ptr b.tls i

def Width (w : Nat) := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

-- Geometry of the two allocated areas. These conditions concern only
-- addresses and permissions, independently of any execution.
structure Layout (b : World) : Prop where
  ready : SysV.ready b.start b.sp = true
  stack : b.start.core.regs.read GP.rsp = some b.sp
  ret : b.start.core.mem.load b.sp 8 = some b.resume
  tls : (TrapSlots.mk ⟨b.tls,0x5c8⟩ 0x488 0x434 0x430).valid = true
  wire : b.wire ≤ 21
  low : b.depth < 2^32
  high : b.upper < 2^32
  placed : ∀ i : Int, 0 < i → i ≤ 0x5c8 → b.addr i = b.tls + i.toNat
  separate : ∀ i w j k, File.allocated i w → File.allocated j k →
    i + (w/8 : Nat) ≤ j ∨ j + (k/8 : Nat) ≤ i →
    b.addr i+w/8 ≤ b.addr j ∨ b.addr j+k/8 ≤ b.addr i
  outside : ∀ i w, File.allocated i w → b.sp+8 ≤ b.addr i ∨ b.addr i+w/8 ≤ b.sp
  got : ∀ p, b.image.service p "_setjmp" = true → ∀ i w, File.allocated i w →
    p+8 ≤ b.addr i ∨ b.addr i+w/8 ≤ p
  call : ∀ i : Int, -4088 ≤ i → i ≤ 0 → (i+8)%16 = 0 →
    SysV.beforeCall (ptr b.sp i) = true ∧ ptr b.sp (i-8)+8 = ptr b.sp i
  buffer : ∀ i j : Int, -4088 ≤ i → i ≤ j → j+256 ≤ 0 → (j+8)%16 = 0 →
    ptr b.sp i ≤ ptr b.sp j ∧ ptr b.sp j % 16 = 0 ∧ ptr b.sp j + 256 < 2^64 ∧
    0 < ptr b.sp j ∧ b.parent ≠ ptr b.sp j

def Holds (b : World) (x : Nat) : Value → Prop
  | .unknown => True
  | .word a => x = a.eval b.arg
  | .input a w => x%2^w = a.eval b.arg
  | .saved i => ∃ j : GP, j.val = i ∧ b.start.core.regs.read j = some x
  | .stack i => x = ptr b.sp i
  | .tls i => x = ptr b.tls i
  | .image p => x = p
  | .parent => x = b.parent
  | .stale => x = b.wire ∧ x ≠ 0
  | .depth => x = b.depth
  | .upper => x = b.upper
  | .shifted => x = b.upper * 2^32
  | .restored => x = Word.bits (· || ·) 64 (b.upper * 2^32) b.depth

structure Memory (b : World) (cs : List Target.Cell) (m : ByteMap) : Prop where
  text : m.Executable b.image.elf.entry.value b.image.elf.body.toList
  ret : m.load b.sp 8 = some b.resume
  got : ∀ p, b.image.service p "_setjmp" = true → m.load p 8 = some b.setjmp
  writable : ∀ i w, File.allocated i w → Width w → RW m (b.addr i) (w/8)
  cells : ∀ c ∈ cs, File.allocated c.addr c.width ∧
    ∃ x, m.load (b.addr c.addr) (c.width/8) = some x ∧ Holds b x c.data ∧ x < 2^c.width

theorem Memory.lookup {f : File} (ok : Memory b f.cells m) (hit : f.lookup i w = some v) :
    ∃ x, m.load (b.addr i) (w/8) = some x ∧ Holds b x v ∧ x < 2^w := by
  obtain ⟨c,found,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  have good := List.find?_some found
  obtain ⟨addr,size⟩ := Bool.and_eq_true_iff.mp good
  cases of_decide_eq_true addr
  cases Nat.eq_of_beq_eq_true size
  exact (ok.cells _ (List.mem_of_find?_eq_some found)).2

theorem Memory.store (geo : Layout b) (ok : Memory b cs m)
    (alloc : File.allocated i w) (width : Width w) (data : Holds b (v%2^w) d) :
    ∃ u, m.store (b.addr i) (w/8) v = some u ∧ Memory b (Target.store cs ⟨i,w,d⟩) u := by
  obtain ⟨u,st,read⟩ := write_bytes (ok.writable _ _ alloc width) v
  have size : 256^(w/8) = 2^w := by rcases width with rfl|rfl|rfl|rfl <;> decide
  rw [size] at read
  refine ⟨u,st,ByteMap.store_exec st ok.text,(apart_load st (geo.outside _ _ alloc)).trans ok.ret,
    fun p h => (apart_load st (geo.got p h _ _ alloc)).trans (ok.got p h),
    fun _ _ a w => keep_rw st (ok.writable _ _ a w),?_⟩
  intro c mem
  have fresh : File.allocated i w ∧ ∃ x, u.load (b.addr i) (w/8) = some x ∧ Holds b x d ∧ x < 2^w :=
    ⟨alloc,_,read,data,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  by_cases eq : c = (⟨i,w,d⟩ : Target.Cell)
  · subst c; exact fresh
  obtain ⟨old,_⟩ := List.mem_filter.mp ((List.mem_cons.mp mem).resolve_left eq)
  obtain ⟨prev,x,hit,den,small⟩ := ok.cells _ old
  have apart := Target.overwritten mem eq
  exact ⟨prev,x,(apart_load st (geo.separate _ _ _ _ prev alloc apart)).trans hit,den,small⟩

end Oath.X64.LLVM.Arch
