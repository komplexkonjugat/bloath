import Oath.X64.Shift

namespace Oath.X64
set_option backward.match.sparseCases false
open Word

def reverseBytes : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x%256 * 256^n + reverseBytes n (x/256)

def parallelBits (deposit : Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, m =>
    if m%2 == 1 then x%2 + 2*parallelBits deposit n (x/2) (m/2)
    else if deposit then 2*parallelBits deposit n x (m/2)
    else parallelBits deposit n (x/2) (m/2)

namespace State

-- Only a register bit index walks a string in memory. A negative index
-- uses floor division, e.g. -1 selects the top bit of the preceding word.
def bitBase (s : State) (d idx : Operand) (offset : Nat) : Effect Operand := do
  match d,idx with
  | .mem a w,.reg .. =>
    let addr ← s.address a
    let delta := (signed w offset / w) * (w/8 : Nat)
    return .mem ⟨false,none,none,1,addr+delta⟩ w
  | _,_ => return d

def bitOp (s : State) (op : Mnemonic) (d idx : Operand) : Effect State := do
  let offset ← s.read idx
  let dst ← s.bitBase d idx offset
  let x ← s.read dst
  let k := offset%d.width
  let c := bit x k
  let t := {s with flags := {cf := some c,zf := s.flags.zf}}
  if op matches .bt then return t
  let set := match op with
    | .bts => true
    | .btc => !c
    | _ => false
  t.write dst (if set == c then x else if set then x+2^k else x-2^k)

def scan (s : State) (op : Mnemonic) (d src : Operand) : Effect State := do
  let w := d.width
  let x ← s.read src
  if op matches .bsf | .bsr then
    let t := {s with flags := {zf := some (x == 0)}}
    if x == 0 then return ← t.undef d
    return ← t.write d (if op matches .bsf then trailing w x else x.log2)
  if op matches .popcnt then
    let flags : Flags := ⟨some false,some false,some false,some (x == 0),some false,some false⟩
    return ← State.write {s with flags} d (ones w x)
  let z := if op matches .tzcnt then trailing w x else if x == 0 then w else w-1-x.log2
  State.write {s with flags := {cf := some (x == 0),zf := some (z == 0)}} d z

def bitResult (s : State) (d : Operand) (z : Nat) (c : Bool) : Effect State :=
  State.write {s with flags := {
    cf := some c,ofl := some false,sf := some (sign d.width z),zf := some (z == 0)}} d z

def lowest (s : State) (op : Mnemonic) (d a : Operand) : Effect State := do
  let w := d.width
  let x ← s.read a
  let low := 2^(trailing w x)
  let z := match op with
    | .blsi => low%2^w
    | .blsmsk => (2*low-1)%2^w
    | _ => x-low
  s.bitResult d z (if op matches .blsi then x != 0 else x == 0)

def bmi (s : State) (op : Mnemonic) (d a b : Operand) : Effect State := do
  let w := d.width
  let x ← s.read a
  let y ← s.read b
  let k := shiftCount w y
  match op with
  | .andn => s.bitResult d (bits (fun i j => !i && j) w x y) false
  | .bextr =>
    let z := x/2^(y%256)%2^(y/256%256)
    State.write {s with flags := {cf := some false,ofl := some false,zf := some (z == 0)}} d z
  | .bzhi => s.bitResult d (x%2^(y%256)) (y%256 ≥ w)
  | .pdep | .pext => s.write d (parallelBits (op matches .pdep) w x y)
  | .rorx => s.write d (rotate false w x k)
  | .shlx => s.write d (x*2^k)
  | .shrx => s.write d (x/2^k)
  | .sarx => s.write d (wrap w (signed w x / (2^k : Int)))
  | _ => throw .unsupported

def mulx (s : State) (hi lo src : Operand) : Effect State := do
  let w := hi.width
  let p := (← s.gp GP.rdx w) * (← s.read src)
  -- The high half wins when both destinations name the same register.
  (← s.write lo (p%2^w)).write hi (p/2^w)

end State
end Oath.X64
