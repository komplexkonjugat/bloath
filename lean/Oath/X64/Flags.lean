namespace Oath.X64
set_option backward.match.sparseCases false

namespace Word

def signed (w x : Nat) : Int :=
  if x < 2^(w-1) then x else (x : Int) - 2^w

def wrap (w : Nat) (x : Int) := (x % (2^w : Int)).toNat
def sext (src dst x : Nat) := wrap dst (signed src x)
def bit (x k : Nat) : Bool := x/2^k%2 == 1
def sign (w x : Nat) := bit x (w-1)
def mask (w : Nat) := 2^w-1

def bits (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => (f (x%2 == 1) (y%2 == 1)).toNat + 2*bits f n (x/2) (y/2)

def ones : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x%2 + ones n (x/2)

def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x%2 == 1 then 0 else 1 + trailing n (x/2)

end Word

structure Flags where
  cf : Option Bool := none
  pf : Option Bool := none
  af : Option Bool := none
  zf : Option Bool := none
  sf : Option Bool := none
  ofl : Option Bool := none

namespace Flags
open Word

def result (w x : Nat) : Flags :=
  {zf := some (x == 0),sf := some (sign w x),pf := some (ones 8 x % 2 == 0)}

def logic (w x : Nat) : Flags := {result w x with cf := some false,ofl := some false}

def arithmetic (sub : Bool) (w x y : Nat) (cin : Bool) : Nat × Flags :=
  let k := cin.toNat
  let raw := if sub then signed w x - signed w y - k else signed w x + signed w y + k
  let z := wrap w raw
  let carry := if sub then decide (x < y+k) else decide (x+y+k ≥ 2^w)
  let aux := if sub then decide (x%16 < y%16+k) else decide (x%16+y%16+k ≥ 16)
  (z,{result w z with cf := some carry, af := some aux, ofl := some (decide (signed w z ≠ raw))})

def incDec (f : Flags) (dec : Bool) (w x : Nat) : Nat × Flags :=
  let (z,g) := arithmetic dec w x 1 false
  (z,{g with cf := f.cf})

theorem keep_carry (f : Flags) (dec : Bool) (w x : Nat) :
    (f.incDec dec w x).2.cf = f.cf := rfl

-- A composite predicate requires all referenced bits, even when the
-- first bit alone would determine a Boolean shortcut.
def both (f : Bool → Bool → Bool) (a b : Option Bool) : Option Bool := do
  let x ← a
  let y ← b
  return f x y

def test (f : Flags) : Nat → Option Bool
  | 0 => f.ofl
  | 1 => f.cf
  | 2 => f.zf
  | 3 => both (· || ·) f.cf f.zf
  | 4 => f.sf
  | 5 => f.pf
  | 6 => both (· != ·) f.sf f.ofl
  | 7 => both (· || ·) f.zf (both (· != ·) f.sf f.ofl)
  | _ => none

def condition (f : Flags) (cc : Nat) :=
  (f.test (cc/2)).map (fun b => if cc%2 == 0 then b else !b)

def Refines (a b : Option Bool) := ∀ v, a = some v → b = some v

structure Extends (f g : Flags) : Prop where
  cf : Refines f.cf g.cf
  pf : Refines f.pf g.pf
  af : Refines f.af g.af
  zf : Refines f.zf g.zf
  sf : Refines f.sf g.sf
  ofl : Refines f.ofl g.ofl

theorem both_refines (op : Bool → Bool → Bool) (a : Refines x y) (b : Refines s t) :
    Refines (both op x s) (both op y t) := by
  intro v h
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
  rw [both,a i hi,b j hj]
  exact h

/-- Every successful condition agrees with every completion of the
    undefined bits. Carry consumers also have to obtain a known CF. -/
theorem condition_stable (ext : Extends f g) (h : condition f cc = some v) :
    condition g cc = some v := by
  have stable (n : Nat) : Refines (f.test n) (g.test n) := by
    unfold test
    split
    · exact ext.ofl
    · exact ext.cf
    · exact ext.zf
    · exact both_refines _ ext.cf ext.zf
    · exact ext.sf
    · exact ext.pf
    · exact both_refines _ ext.sf ext.ofl
    · exact both_refines _ ext.zf (both_refines _ ext.sf ext.ofl)
    · exact fun _ h => h
  obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [condition,stable _ b read]
  rfl

theorem no_overflow_read {f : Flags} (h : f.ofl = none) :
    f.condition 0 = none ∧ f.condition 1 = none := by
  change f.ofl.map _ = none ∧ f.ofl.map _ = none
  rw [h]
  exact ⟨rfl,rfl⟩

end Flags
end Oath.X64
