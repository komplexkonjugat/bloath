import Oath.X64.Bytes

/- A field describes its own representable values. Composition can select
   the next field width from the preceding fields, in either direction.
   Neither direction needs a saved copy of the input instruction. -/
namespace Oath.X64
set_option backward.match.sparseCases false

structure Codec (α : Type) where
  read : Octets → Option (α × Octets)
  write : α → Octets
  valid : α → Prop
  exactBytes : ∀ {xs v rest}, read xs = some (v,rest) → valid v ∧ xs = write v ++ rest
  roundTrip : ∀ v, valid v → ∀ rest, read (write v ++ rest) = some (v,rest)

namespace Codec

def seq (a : Codec α) (b : α → Codec β) : Codec (α × β) where
  read xs := do
    let (u,ys) ← a.read xs
    let (v,zs) ← (b u).read ys
    return ((u,v),zs)
  write p := a.write p.1 ++ (b p.1).write p.2
  valid p := a.valid p.1 ∧ (b p.1).valid p.2
  exactBytes := by
    intro xs p rest h
    obtain ⟨⟨u,ys⟩,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨v,zs⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨va,rfl⟩ := a.exactBytes hu
    obtain ⟨vb,rfl⟩ := (b u).exactBytes hv
    exact ⟨⟨va,vb⟩,(List.append_assoc ..).symm⟩
  roundTrip := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩ rest
    simp only [List.append_assoc,a.roundTrip u hu,bind,Option.bind,(b u).roundTrip v hv]
    rfl

/-- Split a packed field into named parts. The right inverse is checked
    only on representable field values, independently of any input. -/
def parts (a : Codec α) (split : α → β) (pack : β → α)
    (law : ∀ x, pack (split x) = x) : Codec β where
  read xs := (a.read xs).map fun p => (split p.1,p.2)
  write y := a.write (pack y)
  valid y := a.valid (pack y) ∧ split (pack y) = y
  exactBytes := by
    intro xs v rest h
    obtain ⟨⟨u,ys⟩,hu,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    simp only [law]
    exact ⟨⟨(a.exactBytes hu).1,trivial⟩,(a.exactBytes hu).2⟩
  roundTrip := by
    rintro y ⟨ok,eq⟩ rest
    rw [a.roundTrip _ ok,Option.map_some]
    exact congrArg (fun z => some (z,rest)) eq

def emit (v : Nat) : Nat → Octets
  | 0 => []
  | n+1 => v.toUInt8 :: emit (v/256) n

def number : Nat → Octets → Option (Nat × Octets)
  | 0, xs => some (0,xs)
  | _+1, [] => none
  | n+1, x::xs => (number n xs).map fun p => (x.toNat + 256*p.1,p.2)

theorem number_exact (h : number n xs = some (v,rest)) :
    v < 256^n ∧ xs = emit v n ++ rest := by
  induction n generalizing xs v with
  | zero =>
    cases h
    exact ⟨Nat.zero_lt_one,rfl⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨w,ys⟩,read,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      obtain ⟨small,rfl⟩ := ih read
      have lo : x.toNat < 256 := x.toNat_lt
      have hi : (x.toNat + 256*w)/256 = w := by
        rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lo,Nat.zero_add]
      refine ⟨by rw [Nat.pow_succ,← Nat.div_lt_iff_lt_mul (by decide : 0 < 256),hi]; exact small,?_⟩
      have low : (x.toNat + 256*w).toUInt8 = x := by
        apply UInt8.toNat_inj.mp
        change (x.toNat + 256*w)%256 = x.toNat
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]
      rw [emit,hi,low,List.cons_append]

theorem number_emit (ok : v < 256^n) (rest : Octets) :
    number n (emit v n ++ rest) = some (v,rest) := by
  induction n generalizing v with
  | zero =>
    have eq : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ok)
    subst v
    rfl
  | succ n ih =>
    rw [Nat.pow_succ,← Nat.div_lt_iff_lt_mul (by decide : 0 < 256)] at ok
    rw [emit,List.cons_append,number,ih ok,Option.map_some]
    exact congrArg (fun z => some (z,rest)) (Nat.mod_add_div v 256)

def word (n : Nat) : Codec Nat where
  read := number n
  write v := emit v n
  valid v := v < 256^n
  exactBytes := number_exact
  roundTrip _ := number_emit

-- Stop at the first non-prefix, which is consumed too. C4/C5 and 0F
-- introduce their own fixed-width fields after this point.
def legacy (x : UInt8) : Bool :=
  let b := x.toNat
  [0x66,0x2e,0xf2,0xf3].contains b || (0x40 ≤ b && b < 0x50)

def scan : Nat → Octets → Option ((Octets × UInt8) × Octets)
  | 0, _ | _+1, [] => none
  | n+1, x::xs =>
    if legacy x then (scan n xs).map fun p => ((x::p.1.1,p.1.2),p.2)
    else some (([],x),xs)

def leader : Codec (Octets × UInt8) where
  read := scan 15
  write p := p.1 ++ [p.2]
  valid p := p.1.length < 15 ∧ p.1.all legacy = true ∧ legacy p.2 = false
  exactBytes := by
    rintro xs ⟨ps,b⟩ rest
    generalize 15 = n
    induction n generalizing xs ps with
    | zero => intro h; contradiction
    | succ n ih =>
      intro h
      cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [scan] at h
        split at h
        · next yes =>
          obtain ⟨⟨⟨qs,y⟩,tail⟩,step,eq⟩ := Option.map_eq_some_iff.mp h
          cases eq
          obtain ⟨⟨len,all,no⟩,rfl⟩ := ih _ step
          exact ⟨⟨Nat.succ_lt_succ len,by rw [List.all_cons,yes,all]; rfl,no⟩,rfl⟩
        · next no =>
          cases h
          exact ⟨⟨Nat.succ_pos _,rfl,Bool.eq_false_iff.mpr no⟩,rfl⟩
  roundTrip := by
    rintro ⟨ps,b⟩
    generalize 15 = n
    induction ps generalizing n with
    | nil =>
      rintro ⟨len,_,no⟩ rest
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ len)
      | succ n => simp [scan,no]
    | cons x xs ih =>
      rintro ⟨len,ok,no⟩ rest
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ len)
      | succ n =>
        rw [List.all_cons,Bool.and_eq_true] at ok
        rw [List.cons_append,List.cons_append,scan,ite_eq_left ok.1,
          ih n ⟨Nat.lt_of_succ_lt_succ len,ok.2,no⟩,Option.map_some]

end Codec

/-- ModR/M and SIB share the same 2:3:3 field layout. -/
structure Bits where
  hi : Nat
  mid : Nat
  lo : Nat

def Bits.split (v : Nat) : Bits := ⟨v/8/8,v/8%8,v%8⟩
def Bits.pack (b : Bits) : Nat := b.lo + 8*(b.mid + 8*b.hi)

theorem Bits.pack_split (v : Nat) : (split v).pack = v := by
  simp only [pack,split,Nat.mod_add_div]

def Bits.codec (present : Bool) :=
  (Codec.word (if present then 1 else 0)).parts split pack pack_split

end Oath.X64
