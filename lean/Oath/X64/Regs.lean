namespace Oath.X64
set_option backward.match.sparseCases false

abbrev GP := Fin 16

-- Architectural numbering, also used by the decoded ModR/M and SIB.
namespace GP
def rax : GP := 0
def rcx : GP := 1
def rdx : GP := 2
def rbx : GP := 3
def rsp : GP := 4
def rbp : GP := 5
def rsi : GP := 6
def rdi : GP := 7
def r8 : GP := 8
def r9 : GP := 9
def r10 : GP := 10
def r11 : GP := 11
def r12 : GP := 12
def r13 : GP := 13
def r14 : GP := 14
def r15 : GP := 15
end GP

/-- An undefined destination (e.g. BSF on zero) cannot be observed as a
    particular word. A subsequent full or zero-extending write recovers it. -/
structure Regs where
  value : GP → Option UInt64

namespace Regs

def zero : Regs := ⟨fun _ => some 0⟩

def set (r : Regs) (i : GP) (x : Option UInt64) : Regs :=
  ⟨fun j => if i = j then x else r.value j⟩

def read (r : Regs) (i : GP) (width : Nat := 64) (high : Bool := false) : Option Nat :=
  (r.value i).map fun x => (x.toNat / (if high then 256 else 1)) % 2^width

def splice (old : UInt64) (n v : Nat) : UInt64 :=
  (v%n + n*(old.toNat/n)).toUInt64

def write (r : Regs) (i : GP) (w v : Nat) (high : Bool := false) : Regs :=
  r.set i (if w ≥ 32 then some (v%2^w).toUInt64
    else (r.value i).map fun x =>
      if high then splice x 65536 (x.toNat%256 + 256*(v%256)) else splice x (2^w) v)

theorem set_same (r : Regs) (i : GP) (x : Option UInt64) : (r.set i x).value i = x :=
  ite_eq_left rfl

theorem write_other (r : Regs) (ne : i ≠ j) :
    (r.write i w v high).value j = r.value j := ite_eq_right ne

theorem write64 (r : Regs) (i : GP) (v : Nat) :
    (r.write i 64 v).value i = some v.toUInt64 := by
  rw [write,set_same,ite_eq_left (by decide : 64 ≥ 32)]
  exact congrArg some (UInt64.toNat_inj.mp (Nat.mod_mod v (2^64)))

theorem write32 (r : Regs) (i : GP) (v : Nat) :
    ((r.write i 32 v).value i).map UInt64.toNat = some (v%2^32) := by
  rw [write,set_same,ite_eq_left (by decide : 32 ≥ 32)]
  exact congrArg some (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt v (by decide : 0 < 2^32))
    (by decide : 2^32 < 2^64)))

theorem splice_parts (x : UInt64) (v : Nat) (pos : 0 < n) (factor : k*n = 2^64) :
    (splice x n v).toNat/n = x.toNat/n ∧ (splice x n v).toNat%n = v%n := by
  have lt := Nat.mod_lt v pos
  have div : (v%n+n*(x.toNat/n))/n = x.toNat/n := by
    rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add]
  have bound : v%n+n*(x.toNat/n) < 2^64 := by
    rw [← factor,← Nat.div_lt_iff_lt_mul pos,div,Nat.div_lt_iff_lt_mul pos,factor]
    exact x.toNat_lt
  have eq : (splice x n v).toNat = v%n+n*(x.toNat/n) := Nat.mod_eq_of_lt bound
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_mod]
  exact ⟨div,rfl⟩

theorem write_low {r : Regs} (old : r.value i = some x) (width : w = 8 ∨ w = 16) (v : Nat) :
    ∃ y, (r.write i w v).value i = some y ∧
      y.toNat/2^w = x.toNat/2^w ∧ y.toNat%2^w = v%2^w := by
  have small : ¬ w ≥ 32 := by rcases width with rfl | rfl <;> decide
  rw [write,set_same,ite_eq_right small,old]
  refine ⟨splice x (2^w) v,rfl,?_⟩
  rcases width with rfl | rfl
  · exact splice_parts x v (by decide) (by decide : 2^56*2^8 = 2^64)
  · exact splice_parts x v (by decide) (by decide : 2^48*2^16 = 2^64)

theorem write_high {r : Regs} (old : r.value i = some x) (v : Nat) :
    ∃ y, (r.write i 8 v true).value i = some y ∧ y.toNat/65536 = x.toNat/65536 ∧
      y.toNat%256 = x.toNat%256 ∧ y.toNat/256%256 = v%256 := by
  let a := x.toNat%256 + 256*(v%256)
  have lo := Nat.mod_lt x.toNat (by decide : 0 < 256)
  have div : a/256 = v%256 := by
    rw [show a = _ from rfl, Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lo,Nat.zero_add]
  have small : a < 65536 := Nat.lt_mul_of_div_lt
    (div.symm ▸ Nat.mod_lt v (by decide : 0 < 256) : a/256 < 256) (by decide)
  rw [write,set_same,ite_eq_right (by decide : ¬ 8 ≥ 32),old]
  have top := (splice_parts x a (by decide) (by decide : 2^48*65536 = 2^64)).1
  have bound : a + 65536*(x.toNat/65536) < 2^64 := by
    rw [show 2^64 = 2^48*65536 by decide,← Nat.div_lt_iff_lt_mul (by decide : 0 < 65536),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add,
      Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)]
    exact x.toNat_lt
  have eq : (splice x 65536 a).toNat = x.toNat%256 + 256*(v%256 + 256*(x.toNat/65536)) := by
    change (a%65536 + 65536*(x.toNat/65536))%2^64 = _
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt bound,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc]
  refine ⟨splice x 65536 a,rfl,top,?_,?_⟩
  · rw [eq,Nat.add_mul_mod_self_left,Nat.mod_mod]
  · rw [eq,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lo,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_mod]

def saved : List GP := [GP.rbx,GP.rbp,GP.r12,GP.r13,GP.r14,GP.r15]

def preserved (before after : Regs) : Bool :=
  saved.all fun i => (before.value i).isSome && decide (before.value i = after.value i)

theorem callee_saved (h : preserved before after = true) (mem : i ∈ saved) :
    ∃ x, before.value i = some x ∧ after.value i = some x := by
  obtain ⟨defd,eq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i mem)
  rw [← of_decide_eq_true eq]
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp defd
  exact ⟨x,hx,hx⟩

end Regs
end Oath.X64
