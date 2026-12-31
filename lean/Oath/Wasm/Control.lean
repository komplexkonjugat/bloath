import Oath.Wasm.Instance

/- The cursor points just past the instruction being executed. Blocks
   and calls have separate stacks: a branch cannot escape the current
   function, and a return cannot see the caller's saved operands. -/
namespace Oath.Wasm
open BIR.Generic (FP)
set_option backward.match.sparseCases false

structure Cursor where
  store : Instance
  out : Types
  frame : Frame
  callers : List Frame

def Cursor.state (c : Cursor) : State := ⟨c.store,c.out,.run c.frame c.callers⟩

def Cursor.stack (c : Cursor) (xs : Stack) : Cursor :=
  {c with frame := {c.frame with stack := xs}}

def Cursor.push (c : Cursor) (v : Value) := (c.stack (v::c.frame.stack)).state

-- A single deterministic dispatch precedes every choice. Only a
-- computed arithmetic word or a grow request can offer alternatives.
inductive Plan where
  | tick (s : State)
  | produce (c : Cursor) (f : FP) (t : Val) (x : Nat)
  | growth (success failure : State)

namespace Cursor

def fault (c : Cursor) (why : Fault) := Plan.tick (c.state.abort why)

def emit (c : Cursor) (e : Effect) (ys : Stack) : Option Plan := do
  let xs ← e.apply c.frame.stack ys
  return .tick (c.stack xs).state

-- This property is about the computation itself, before the next
-- continuation is checked. It includes the untouched operand suffix.
theorem emit_preserves {c : Cursor} {e : Effect} {ys : Stack} {p : Plan}
    (h : c.emit e ys = some p) :
    ∃ args rest, c.frame.stack = args ++ rest ∧ types args = e.pop ∧ types ys = e.push ∧
      p = .tick (c.stack (ys ++ rest)).state := by
  obtain ⟨xs,applied,tick⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨args,rest⟩,pop,done⟩ := Option.bind_eq_some_iff.mp applied
  dsimp only at done
  split at done
  · next valid =>
    cases done
    cases tick
    exact ⟨args,rest,(operands_typed pop).1,(operands_typed pop).2,valid,rfl⟩
  · contradiction

def calculate (c : Cursor) (e : Effect) (rest : Stack) (v : Calculation) : Option Plan := do
  let [t] := e.push | none
  match v with
  | .exact x => c.emit e [word t x]
  | .arithmetic f x => return .produce (c.stack rest) f t x
  | .trap => return c.fault .arithmetic

def call (c : Cursor) (i : Nat) (args rest : Stack) : Option Plan := do
  let next ← Frame.make c.store.module i args.reverse
  return .tick ⟨c.store,c.out,.run next ((c.stack rest).frame::c.callers)⟩

def leave (c : Cursor) (explicit : Bool) : Option Plan := do
  let (vs,rest) ← operands c.frame.fn.sig.effect.push c.frame.stack
  guard (explicit || rest.isEmpty)
  match c.callers with
  | [] => return .tick ⟨c.store,c.out,.returned vs⟩
  | f::fs => return .tick ⟨c.store,c.out,.run {f with stack := vs ++ f.stack} fs⟩

def resume (c : Cursor) (vs : Stack) (l : Label) (ls : List Label) : Plan :=
  let f := {c.frame with stack := vs ++ l.saved, code := l.after, labels := ls}
  .tick ⟨c.store,c.out,.run f c.callers⟩

def finish (c : Cursor) : Option Plan := do
  guard c.frame.code.isEmpty
  match c.frame.labels with
  | [] => c.leave false
  | l::ls =>
    guard (types c.frame.stack == l.result)
    return c.resume c.frame.stack l ls

def branch (c : Cursor) (depth : Nat) : Option Plan := do
  if depth = c.frame.labels.length then return ← c.leave true
  let l::ls := c.frame.labels.drop depth | none
  let (vs,_) ← operands l.target c.frame.stack
  match l.restart with
  | none => return c.resume vs l ls
  | some (_,body) =>
    let f := {c.frame with stack := vs, code := body, labels := l::ls}
    return .tick ⟨c.store,c.out,.run f c.callers⟩

-- Split only at the delimiters of the current region. Nested else/end
-- instructions belong to its children and stay in the selected code.
structure Arms where
  yes : List Instr
  no : List Instr
  after : List Instr

def splitArms : List Instr → Nat → List Instr → Option (List Instr) → Option Arms
  | [],_,_,_ => none
  | op::ops,depth,acc,first =>
    match op with
    | .block _ | .loop _ | .branchIf _ => splitArms ops (depth+1) (op::acc) first
    | .otherwise =>
      if depth = 0 then
        if first.isSome then none else splitArms ops 0 [] (some (.finish::acc).reverse)
      else splitArms ops depth (op::acc) first
    | .finish =>
      if depth = 0 then
        let last := (.finish::acc).reverse
        match first with
        | some yes => some ⟨yes,last,ops⟩
        | none => some ⟨last,[.finish],ops⟩
      else splitArms ops (depth-1) (op::acc) first
    | _ => splitArms ops depth (op::acc) first

def enter (c : Cursor) (t : BlockType) (loop take : Bool) : Option Plan := do
  let sig ← c.store.module.blockSig t
  let arms ← splitArms c.frame.code 0 [] none
  let (args,base) ← operands sig.effect.pop c.frame.stack
  let l : Label := ⟨base,arms.after,sig.effect.push,if loop then some (sig.effect.pop,arms.yes) else none⟩
  let f := {c.frame with
    code := if take then arms.yes else arms.no
    stack := args
    labels := l::c.frame.labels}
  return .tick ⟨c.store,c.out,.run f c.callers⟩

def condition (c : Cursor) : Option (Nat × Cursor) := do
  let v::rest := c.frame.stack | none
  guard (v.ty == .i32)
  return (v.bits,c.stack rest)

def select (c : Cursor) (t : Option Val) : Option Plan := do
  let (i,k) ← c.condition
  let b::a::rest := k.frame.stack | none
  guard (a.ty == b.ty && t.elim (!isRef a.ty) (· == a.ty))
  return .tick ((k.stack rest).push (if i = 0 then b else a))

theorem select_bits (c : Cursor) (a b : Value) (n : Nat) (rest : Stack)
    (same : a.ty = b.ty) (num : isRef a.ty = false) :
    (c.stack (word .i32 n::b::a::rest)).select none =
      some (.tick ((c.stack rest).push (if (word .i32 n).bits = 0 then b else a))) := by
  obtain ⟨t,x,hx⟩ := a
  obtain ⟨u,y,hy⟩ := b
  change t = u at same
  subst u
  cases t <;> first | rfl | contradiction

end Cursor
end Oath.Wasm
