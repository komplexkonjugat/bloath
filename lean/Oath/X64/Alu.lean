import Oath.X64.State

namespace Oath.X64.State
set_option backward.match.sparseCases false
open Word

def binary (s : State) (op : Mnemonic) (d src : Operand) : Effect State := do
  let w := d.width
  let x ← s.read d
  let y ← s.source w src
  let borrow := op matches .sub | .sbb | .cmp
  let cin ← if op matches .adc | .sbb then need .undefinedFlag s.flags.cf else pure false
  let (z,flags) := Flags.arithmetic borrow w x y cin
  if op matches .cmp then return {s with flags}
  State.write {s with flags} d z

def logical (s : State) (op : Mnemonic) (d src : Operand) : Effect State := do
  let w := d.width
  let x ← s.read d
  let y ← s.source w src
  let z := match op with
    | .or => bits (· || ·) w x y
    | .xor => bits (· != ·) w x y
    | _ => bits (· && ·) w x y
  let t := {s with flags := Flags.logic w z}
  if op matches .test then return t
  t.write d z

def unary (s : State) (op : Mnemonic) (d : Operand) : Effect State := do
  let w := d.width
  let x ← s.read d
  if op matches .not then return ← s.write d (mask w - x)
  let (z,flags) := if op matches .neg then Flags.arithmetic true w 0 x false
    else s.flags.incDec (op matches .dec) w x
  State.write {s with flags} d z

-- The byte variants use AH:AL, never DL:AL.
def writePair (s : State) (w lo hi : Nat) :=
  if w == 8 then s.put GP.rax (lo + 256*hi) 16
  else (s.put GP.rax lo w).put GP.rdx hi w

def product (w x y : Nat) (isSigned : Bool) : Nat × Flags :=
  let p := if isSigned then signed w x * signed w y else (x : Int)*y
  let lost := if isSigned then decide (signed w (wrap w p) ≠ p) else decide (x*y ≥ 2^w)
  (wrap (2*w) p,{cf := some lost,ofl := some lost})

def multiply (s : State) (isSigned : Bool) (a : Operand) : Effect State := do
  let w := a.width
  let (z,flags) := product w (← s.gp GP.rax w) (← s.read a) isSigned
  return State.writePair {s with flags} w (z%2^w) (z/2^w)

def imul (s : State) (d a b : Operand) : Effect State := do
  let (z,flags) := product d.width (← s.read a) (← s.source d.width b) true
  State.write {s with flags} d z

-- The dividend has twice the divisor's width. Division truncates toward
-- zero, and quotient overflow is checked before either register changes.
def quotient (isSigned : Bool) (w x y : Nat) : Effect (Nat × Nat) := do
  if y == 0 then throw .divide
  if isSigned then
    let a := signed (2*w) x
    let b := signed w y
    let q := a.tdiv b
    if signed w (wrap w q) ≠ q then throw .divide
    return (wrap w q,wrap w (a.tmod b))
  if x/y ≥ 2^w then throw .divide
  return (x/y,x%y)

theorem divide_zero (sign : Bool) (w x : Nat) :
    quotient sign w x 0 = .error .divide := rfl

def divide (s : State) (isSigned : Bool) (a : Operand) : Effect State := do
  let w := a.width
  let lo ← s.gp GP.rax w
  let hi ← if w == 8 then s.gp GP.rax 8 true else s.gp GP.rdx w
  let (q,r) ← quotient isSigned w (lo+hi*2^w) (← s.read a)
  return State.writePair {s with flags := {}} w q r

end Oath.X64.State
