import Oath.X64.State

namespace Oath.X64
set_option backward.match.sparseCases false
open Word

def shiftCount (w count : Nat) := count % (if w == 64 then 64 else 32)

-- A zero count preserves even undefined bits. SHL and SHR make CF
-- undefined at and beyond the operand width. SAR keeps shifting the sign.
def shift (op : Mnemonic) (f : Flags) (w x count : Nat) : Nat × Flags :=
  let k := shiftCount w count
  if k == 0 then (x,f) else
  let left := op matches .shl
  let arith := op matches .sar
  let z := if left then x*2^k%2^w
           else if arith then wrap w (signed w x / (2^k : Int))
           else x/2^k
  let cf := if k ≥ w && !arith then none
            else some (if left then bit x (w-k) else bit x (min k w - 1))
  (z,{Flags.result w z with cf,ofl := if k == 1 then some (sign w x != sign w z) else none})

theorem shift_zero (op : Mnemonic) (f : Flags) (w x count : Nat)
    (h : shiftCount w count = 0) : shift op f w x count = (x,f) := by
  simp only [shift,h]
  rfl

theorem shift_multi (op : Mnemonic) (f : Flags) (w x count : Nat)
    (h : 1 < shiftCount w count) : (shift op f w x count).2.ofl = none := by
  have nz := Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one h)
  have ne := Nat.ne_of_gt h
  simp only [shift,Nat.beq_eq_true_eq,nz,ne,ite_false]

def rotate (left : Bool) (w x k : Nat) : Nat :=
  (if left then x*2^k + x/2^(w-k) else x/2^k + x*2^(w-k)) % 2^w

def rotateFlags (op : Mnemonic) (f : Flags) (w x count : Nat) : Effect (Nat × Flags) := do
  let k := shiftCount w count
  if k == 0 then return (x,f)
  let through := op matches .rcl | .rcr
  let left := op matches .rol | .rcl
  let ring := w + through.toNat
  let n := k % ring
  if through && n == 0 then return (x,{f with ofl := none})
  let input ← if through then do
      let c ← need .undefinedFlag f.cf
      pure (x + c.toNat*2^w)
    else pure x
  let out := rotate left ring input n
  let z := out%2^w
  let c := if through then bit out w else if left then bit z 0 else sign w z
  let overflow := sign w z != (if left then c else bit z (w-2))
  return (z,{f with cf := some c,ofl := if k == 1 then some overflow else none})

namespace State

def shiftOp (s : State) (op : Mnemonic) (d count : Operand) : Effect State := do
  let x ← s.read d
  let c ← s.read count
  let (z,f) ← if op matches .shl | .shr | .sar then
      pure (shift op s.flags d.width x c) else rotateFlags op s.flags d.width x c
  State.write {s with flags := f} d z

def doubleShift (s : State) (left : Bool) (d src count : Operand) : Effect State := do
  let w := d.width
  let x ← s.read d
  let y ← s.read src
  let k := shiftCount w (← s.read count)
  if k == 0 then return ← s.write d x
  if k > w then return ← State.undef {s with flags := {}} d
  let z := (if left then x*2^k + y/2^(w-k) else x/2^k + y*2^(w-k)) % 2^w
  let c := if left then bit x (w-k) else bit x (k-1)
  let flags := {Flags.result w z with
    cf := some c, ofl := if k == 1 then some (sign w x != sign w z) else none}
  State.write {s with flags} d z

end State
end Oath.X64
