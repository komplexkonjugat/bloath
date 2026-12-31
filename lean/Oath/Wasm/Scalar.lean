import Oath.Wasm.Trap
import Oath.BIR.Generic.Calls

/- The internal calling convention passes one i64 per raw scalar word.
   Narrow values are zero extended. Signed interpretation occurs at the
   operation, including before a widening cast or an arithmetic shift. -/
namespace Oath.Wasm.Structural
open Oath.BIR (Loc)
open Oath.BIR.Generic (Integer Arithmetic Action Binding)
set_option backward.match.sparseCases false

structure Layout where
  id : Nat
  arity : Nat
  slots : Nat
  regs : Nat
  deriving DecidableEq

def Layout.pc (l : Layout) := l.slots + l.regs

def Layout.addr (l : Layout) : Loc → Nat
  | .slot i => i
  | .reg i => l.slots + i

def Layout.has (l : Layout) : Loc → Bool
  | .slot i => i < l.slots
  | .reg i => i < l.regs

inductive Expr where
  | lit (n : Nat)
  | read (src : Loc)
  | bin (op : Nat) (x y : Expr)
  | choose (cond yes no : Expr)

def i64 (n : Nat) := Instr.int64 (signedWord 64 n)

def Expr.ops (l : Layout) : Expr → List Instr
  | .lit n => [i64 n]
  | .read x => [.localGet (l.addr x)]
  | .bin op x y =>
    x.ops l ++ y.ops l ++ [.numeric op] ++ (if op ≤ 0x5a then [.numeric 0xad] else [])
  | .choose c y n => y.ops l ++ n.ops l ++ c.ops l ++ [.numeric 0xa7,.select none]

def Expr.cut (w : Nat) (x : Expr) : Expr :=
  if w = 64 then x else .bin 0x82 x (.lit (2^w))

def Expr.extend (t : Integer) (x : Expr) : Expr :=
  if t.signed && t.bits != 64 then
    .choose (.bin 0x5a x (.lit (t.modulus/2))) (.bin 0x7d x (.lit t.modulus)) x
  else x

def reg (r : Nat) := Expr.read (.reg r)

def binary (t : Integer) (tag : Nat) (a b : Expr) : Option Expr :=
  let x := a.extend t
  let y := b.extend t
  let cmp := fun signed unsigned => Expr.bin (if t.signed then signed else unsigned) x y
  let shift := Expr.bin 0x82 b (.lit t.bits)
  match tag with
  | 5 => some (.cut t.bits (.bin 0x7c a b))
  | 6 => some (.cut t.bits (.bin 0x7d a b))
  | 7 => some (.cut t.bits (.bin 0x7e a b))
  | 9 => some (.bin 0x83 a b)
  | 10 => some (.bin 0x84 a b)
  | 11 => some (.bin 0x85 a b)
  | 21 => some (.bin 0x51 a b)
  | 22 => some (.bin 0x52 a b)
  | 23 => some (cmp 0x53 0x54)
  | 24 => some (cmp 0x57 0x58)
  | 25 => some (cmp 0x55 0x56)
  | 26 => some (cmp 0x59 0x5a)
  | 34 => some (.cut t.bits (.bin 0x86 a shift))
  | 35 => some (.cut t.bits (.bin (if t.signed then 0x87 else 0x88) x shift))
  | _ => none

inductive Statement where
  | put (dst : Loc) (value : Expr)
  | forget
  | jump (dest : Expr)
  | call (dst index : Nat) (args : List Loc)
  | ret (reg : Nat)
  | fail (kind : Nat)
  | check (test : Expr) (kind : Nat) (next : Statement)

-- For a wrapped sum r = a + b, the decoded sum is exact iff the
-- sign corrections of a and b balance the carry and the sign of r.
-- Reorder subtraction as a = r + b, including negation as 0 - b.
def imbalance (t : Integer) (a b r : Expr) : Expr :=
  let carry := Expr.bin 0x54 r a
  let sign := fun x => Expr.bin 0x5a x (.lit (t.modulus/2))
  if t.signed then
    .bin 0x52 (.bin 0x7c (sign a) (sign b)) (.bin 0x7c carry (sign r))
  else carry

-- Use comparisons before division. In particular rem_s itself would
-- accept min % -1, whereas a checked BIR operation raises overflow.
def arithmetic (d : Nat) (t : Integer) (op : Arithmetic) (a b : Expr)
    (proved : Bool) : Statement :=
  let x := a.extend t
  let y := b.extend t
  let save := fun v => Statement.put (.reg d) (.cut t.bits v)
  let test := fun c k s => if proved then s else Statement.check c k s
  let neg := fun z => Expr.bin 0x53 z (.lit 0)
  let abs := fun z => Expr.choose (neg z) (.bin 0x7d (.lit 0) z) z
  let half := t.modulus/2
  let ge := fun x y => Expr.bin 0x5a x y
  let eq := fun x y => Expr.bin 0x51 x y
  let combine := fun bad s => test bad 0 s
  match op with
  | .add =>
    let r := Expr.bin 0x7c a b
    combine (imbalance t a b (r.cut t.bits)) (save r)
  | .sub | .neg =>
    let u := if op = .neg then Expr.lit 0 else a
    let v := if op = .neg then a else b
    let r := Expr.bin 0x7d u v
    combine (imbalance t (r.cut t.bits) v u) (save r)
  | .mul =>
    let u := if t.signed then abs x else a
    let v := if t.signed then abs y else b
    let limit := if t.signed then
        Expr.choose (.bin 0x52 (neg x) (neg y)) (.lit half) (.lit (half-1))
      else .lit (t.modulus-1)
    let divisor := Expr.choose (eq v (.lit 0)) (.lit 1) v
    combine (.bin 0x83 (.bin 0x52 v (.lit 0)) (.bin 0x56 u (.bin 0x80 limit divisor)))
      (save (.bin 0x7e a b))
  | .div | .rem =>
    let k := if op = .div then 0x7f else 0x81
    let s := save (.bin (if t.signed then k else k+1) x y)
    let s := if t.signed then
        combine (.bin 0x83 (eq a (.lit half)) (eq b (.lit (t.modulus-1)))) s
      else s
    test (eq b (.lit 0)) 1 s
  | .shl | .shr =>
    let shift := if op = .shl then Expr.bin 0x86 a b else .bin (if t.signed then 0x87 else 0x88) x b
    test (ge b (.lit t.bits)) 2 (save shift)

def width (n : Nat) := 0 < n && n ≤ 64

def number (fs : List Layout) (id : Nat) :=
  (fs.zipIdx.find? (fun p => p.1.id == id)).map Prod.snd

def arguments : List Binding → Nat → Bool
  | [],_ => true
  | b::bs,n => b.slot == n && b.path.isEmpty &&
    (b.type matches .leaf (.word _)) && arguments bs (n+1)

def lower (fs : List Layout) (a : Action) : Option Statement := do
  match a with
  | .literal d n => guard (n < 2^64); return .put (.reg d) (.lit n)
  | .baked d c =>
    let .word n ← c.eval | none
    guard (n < 2^64)
    return .put (.reg d) (.lit n)
  | .copy d x _ => return .put d (.read x)
  | .drop _ => return .forget
  | .cast d t u x =>
    guard (width t.bits && width u.bits)
    return .put (.reg d) (.cut u.bits (.extend t (reg x)))
  | .negWrap d t x =>
    guard (width t.bits)
    return .put (.reg d) (.cut t.bits (.bin 0x7d (.lit 0) (reg x)))
  | .complement d w x =>
    guard (width w)
    return .put (.reg d) (.bin 0x7d (.lit (2^w-1)) (reg x))
  | .binary d t k x y =>
    guard (width t.bits)
    return .put (.reg d) (← binary t k (reg x) (reg y))
  | .guard (.arithmetic d t op x y) b =>
    guard (width t.bits && (b == .checked || b == .proved))
    return arithmetic d t op (reg x) (reg y) (b == .proved)
  | .jump j => return .jump (.lit j)
  | .branch c y n => return .jump (.choose (reg c) (.lit y) (.lit n))
  | .switch x cases default =>
    return .jump (cases.foldr (fun p rest =>
      .choose (.bin 0x51 (reg x) (.lit p.1)) (.lit p.2) rest) (.lit default))
  | .direct d _ g bs _ =>
    guard (arguments bs 0)
    return .call d (← number fs g) (bs.map Binding.src)
  | .ret r => return .ret r
  | .trap k => guard (k < 9); return .fail k
  | _ => none

end Oath.Wasm.Structural
