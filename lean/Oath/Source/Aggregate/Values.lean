import Oath.Source.Control.Refinement
import Oath.BIR.Generic.SafetyBinary

/- Source values are immutable, including after a store. A load names
   the particular version of the array or buffer on which it operates.
   The only representation parameter is a renaming of nominal types.
   No instruction, block, register or bounds hint occurs in a term. -/
namespace Oath.Source.Aggregate
open BIR.Generic (Datum Integer FieldPath Shape)
set_option backward.match.sparseCases false

inductive Sequence where
  | array (shape : Shape)
  | vec (width : Nat)
  | text
  deriving DecidableEq

inductive Op where
  | calc (op : Scalar.Op)
  | pack (form : BIR.Generic.Form)
  | project (path : FieldPath)
  | update (path : FieldPath)
  | tag (decl bits : Nat)
  | array (width : Nat)
  | repeat (width n : Nat)
  -- Keep the source allocation site in the symbolic value. Two live
  -- owners can have identical contents and different last uses.
  | literal (site : Nat) (data : Bytes)
  | same
  | empty (site width : Nat)
  | filled (site width : Nat)
  | push (width : Nat)
  | truncate (width : Nat)
  | length (seq : Sequence)
  | read (seq : Sequence)
  | write (seq : Sequence)
  deriving DecidableEq

abbrev Result := Option (Except Nat Datum)

def bits (v : Datum) (w : Nat) : Option Nat :=
  match v with
  | .word n => do guard (n < 2^w); return n
  | .lanes .. | .text .. | .tuple .. | .record .. | .variant .. | .owned .. | .slice ..
  | .buffer .. | .bufferRef .. | .loan .. | .fixed .. | .other .. => none

def string : Datum → Option Bytes
  | .text xs => if BIR.Generic.validText xs then some xs else none
  | .word .. | .lanes .. | .tuple .. | .record .. | .variant .. | .owned .. | .slice ..
  | .buffer .. | .bufferRef .. | .loan .. | .fixed .. | .other .. => none

def size : Sequence → Datum → Option Nat
  | .array ⟨w,.owned n⟩,.owned t k _ => do
    guard (t = w ∧ k = n ∧ k < 2^64)
    return k
  | .array ⟨w,.slice extent⟩,.slice t xs => do
    guard (t = w ∧ (extent = none ∨ extent = some xs.length) ∧ xs.length < 2^64)
    return xs.length
  | .vec w,.buffer (.word t) n _ => do
    guard (t = w ∧ n < 2^64)
    return n
  | .text,v => (string v).map List.length
  | _,_ => none

def getAt (seq : Sequence) (a j : Datum) : Result := do
  let n ← size seq a
  let i ← bits j 64
  if n ≤ i then return .error 3
  match a with
  | .owned w _ xs => guard (xs i < 2^w); return .ok (.word (xs i))
  | .slice w xs =>
    let b := BIR.Generic.sliceWord xs i
    guard (b < 2^w)
    return .ok (.word b)
  | .buffer (.word w) _ xs => return .ok (.word (← bits (xs i) w))
  | .text xs => return .ok (.word (BIR.Generic.sliceWord xs i))
  | .word .. | .lanes .. | .tuple .. | .record .. | .variant ..
  | .buffer (.object _) .. | .bufferRef .. | .loan .. | .fixed .. | .other .. => none

def setAt (seq : Sequence) (a j v : Datum) : Result := do
  let n ← size seq a
  let i ← bits j 64
  match a with
  | .owned w k xs =>
    let b ← bits v w
    return if n ≤ i then .error 3 else .ok (.owned w k (BIR.storeByte xs i b))
  | .buffer (.word w) k xs =>
    let b ← bits v w
    return if n ≤ i then .error 3 else .ok (.buffer (.word w) k (BIR.Generic.putWord xs i b))
  | .word .. | .lanes .. | .tuple .. | .record .. | .variant .. | .slice .. | .text ..
  | .buffer (.object _) .. | .bufferRef .. | .loan .. | .fixed .. | .other .. => none

def Op.run : Op → List Datum → Result
  | .calc op,[a,b] => do
    let x ← bits a op.input.width
    let y ← bits b op.input.width
    return (op.run x y).map Datum.word
  | .pack f,vs => some (.ok (f.pack vs))
  | .project p,[v] => Except.ok <$> v.readPath p
  | .update p,[v,y] => Except.ok <$> v.writePath y p
  | .tag d w,[.variant k i _] => do
    guard (k = d ∧ i < 2^w)
    return .ok (.word i)
  | .array w,vs => Except.ok <$> BIR.Generic.arrayData (some w) vs
  | .repeat w n,[v] => do
    guard (n < 2^64)
    let b ← bits v w
    return .ok (.owned w n (fun _ => b))
  | .literal _ data,[] => some (.ok (.text data))
  | .same,[a,b] => do
    let x ← string a
    let y ← string b
    return .ok (.word (decide (x = y)).toNat)
  | .empty _ w,[] => some (.ok (.buffer (.word w) 0 (fun _ => .other [])))
  | .filled _ w,[count,v] => do
    let n ← bits count 64
    let b ← bits v w
    return .ok (.buffer (.word w) n (fun _ => .word b))
  | .push w,[.buffer (.word t) n xs,v] => do
    guard (t = w ∧ n+1 < 2^64)
    let b ← bits v w
    return .ok (.buffer (.word w) (n+1) (BIR.Generic.putWord xs n b))
  | .truncate w,[.buffer (.word t) n xs,v] => do
    guard (t = w ∧ n < 2^64)
    return .ok (.buffer (.word w) (min n (← bits v 64)) xs)
  | .length seq,[a] => do return .ok (.word (← size seq a))
  | .read seq,[a,i] => getAt seq a i
  | .write seq,[a,i,v] => setAt seq a i v
  | _,_ => none

abbrev Inputs := Nat → Datum

-- A binary spine avoids nonstructural recursion through lists of terms.
inductive Value where
  | input (i : Nat)
  | word (n : Nat)
  | app (op : Op) (args : Value)
  | nil
  | cons (head tail : Value)
  deriving DecidableEq

def spine : List Value → Value
  | [] => .nil
  | a::xs => .cons a (spine xs)

def apply (op : Op) (args : List Value) := Value.app op (spine args)

def elements : Datum → List Datum
  | .tuple xs => xs
  | _ => []

-- An application can only be bound on the successful successor of its
-- event. The dummy result is never substituted for a trapping event.
def Value.eval (x : Inputs) : Value → Datum
  | .input i => x i
  | .word n => .word n
  | .nil => .tuple []
  | .cons a b => .tuple (a.eval x :: elements (b.eval x))
  | .app op vs => ((op.run (elements (vs.eval x))).bind Except.toOption).getD (.other [])

theorem spine_eval (x : Inputs) (vs) : (spine vs).eval x = .tuple (vs.map (Value.eval x)) := by
  induction vs with
  | nil => rfl
  | cons a xs ih => simp only [spine,Value.eval,ih,elements,List.map_cons]

theorem apply_eval {op : Op} (ok : op.run (vs.map (Value.eval x)) = some (.ok v)) :
    (apply op vs).eval x = v := by
  rw [apply,Value.eval,spine_eval,elements,ok]; rfl

end Oath.Source.Aggregate
