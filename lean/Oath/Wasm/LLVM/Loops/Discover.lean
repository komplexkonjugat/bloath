import Oath.Wasm.LLVM.Loops.Rotation
import Oath.Wasm.LLVM.Loops.Search

/- Discovery only proposes bindings. The proof consumes Book.accept on
   the original instruction streams, independently of how we found the
   cut. In particular a promoted pointer has to recur at its byte stride,
   even when the peeled load happened to use the correct base. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Generic (Action Code)
set_option backward.match.sparseCases false

structure Plan where
  p : Image
  spec : Spec
  entry : Point
  head : Nat

namespace Plan
def rows (spec : Spec) := spec.code.filter (fun x => x.1.definition == spec.id)

def block (spec : Spec) (i : Nat) :=
  ((rows spec).filter (fun x => x.1.block == i)).map fun x => x.2.action

def header (spec : Spec) : Option Nat :=
  (rows spec).findSome? fun (site,i) => do
    let .jump h := i.action | none
    guard (h ≤ site.block)
    let body := block spec h
    guard (body.any (fun | .binary _ _ 23 .. => true | _ => false))
    guard (body.any (fun | .branch .. => true | _ => false))
    return h

def reads (a : Plan) : List Nat :=
  (block a.spec a.head).filterMap fun
    | .copy (.reg _) (.slot i) _ => some i
    | _ => none

def before (a : Plan) (b : Book) : Option (S × T) := do
  let c::_ := b.entries | none
  let s ← S.walk a.spec.code c.laws (some a.head) (2*a.spec.code.length+1)
    (b.initial.src a.spec.id a.entry)
  let t ← T.walk a.p c.laws a.p.limit (b.initial.dst a.entry)
  guard (s.val.2.isNone && t.val.stop.isNone)
  return (s.val.1,t.val)

def cuts (a : Plan) (b : Book) : Option (List Point) := do
  let (s,t) ← a.before b
  let h := point s t
  let c::_ := b.iterations | none
  let next ← T.walk a.p c.laws a.p.limit (b.invariant.dst h)
  guard next.val.stop.isNone
  let h' := point s next.val
  return if h = h' then [h] else [h,h']

-- A register at the entry is eligible for a loop-carried variable
-- only if the residual loop actually assigns it.
def carried (t : T) (e : E) : Option Nat :=
  t.frame.locals.findSome? fun (i,x) => do
    guard (x.e = e)
    guard (t.frame.code.any fun
      | .localSet j | .localTee j => i == j
      | _ => false)
    return i

def search (a : Plan) (view needle : Nat) : Option Search := do
  let [lo,hi] := a.reads | none
  let probe : Search := ⟨view,needle,lo,hi,0,0⟩
  let (_,t) ← a.before (probe.book a.p)
  return {probe with targetLo := ← carried t (.num 0),targetHi := ← carried t Search.count}

def literal (xs : List Action) (reg : Nat) : Option Nat :=
  xs.findSome? fun | .literal d n => if d = reg then some n else none | _ => none

def slot (xs : List Action) (reg : Nat) : Option Nat :=
  xs.findSome? fun
    | .copy (.reg d) (.slot i) _ => if d = reg then some i else none
    | _ => none

def stopTest (a : Plan) : Option (Nat × Nat) :=
  (rows a.spec).findSome? fun (site,i) => do
    let .binary _ _ 21 x y := i.action | none
    let xs := block a.spec site.block
    return (← slot xs x,← literal xs y)

def rotate (a : Plan) (arg : Nat) (view : Bool) : Option Rotation := do
  let iv::_ := a.reads | none
  let (acc,stop) ← a.stopTest
  let probe : Rotation := ⟨view,arg,iv,acc,0,0,0,stop,.num 0⟩
  let (s,t) ← a.before (probe.book a.p)
  let some (.scalar (.num seed)) := s.get (.slot acc) | none
  let q := point s t
  let cycle ← S.walk a.spec.code probe.laws (some a.head) (2*a.spec.code.length+1)
    ((probe.book a.p).invariant.src a.spec.id q)
  let some (.scalar update) := cycle.val.1.get (.slot acc) | none
  let targetIV ← carried t (.num 1)
  let targetAcc ← carried t (.num seed)
  return {probe with seed,update,targetIV,targetAcc}

end Plan
end Oath.Wasm.LLVM.Loops
