import Oath.Wasm.Handler

/- Finite checks on the emitted control skeleton. A call is checked at its
   signature and continuation; the callee body is checked once, regardless
   of the number or depth of dynamic invocations. -/
namespace Oath.Wasm.Structural
open Oath.BIR (Loc Origin)
open Oath.BIR.Generic (Values Datum)
set_option backward.match.sparseCases false

def assignment (l : Layout) (c : Site) (d : Loc) (tail : List Instr) :=
  l.has d && decide (c.ty (l.addr d) = some .i64) && c.ready tail []

def jumpTarget (c : Site) : Option Point := do
  let [_,loop] := c.labels | none
  let some ([],body) := loop.restart | none
  return ⟨{c with labels := [loop]},body⟩

theorem restart_loop {c : Site} {h : Point} {ls : Locals} {fs : List Frame} {rest : List Instr}
    (target : jumpTarget c = some h) :
    dispatch (c.atOps ls fs (.br 1::rest) []) = some (.tick (h.state ls fs)) := by
  obtain ⟨m,fn,labs⟩ := c
  unfold jumpTarget at target
  dsimp only at target
  split at target <;> try contradiction
  next first loop =>
    obtain ⟨xs,ys,ts,restart⟩ := loop
    dsimp only at target
    split at target <;> try contradiction
    cases target; rfl

def gets (l : Layout) (xs : List Loc) := xs.map (fun x => Instr.localGet (l.addr x))

def loadOK (l : Layout) (c : Site) (rest : List Instr) : List Loc → Types → Bool
  | [],ts => c.ready rest ts
  | x::xs,ts => c.ready (gets l (x::xs) ++ rest) ts && loadOK l c rest xs (.i64::ts)

def checkTail (l : Layout) (o : Origin) (k : Nat) (next : Statement) (rest : List Instr) :=
  handler (record l.id o k) ++ .finish::(next.ops l o ++ rest)

def checkIf (c : Site) (tail : List Instr) (r : Record) (after : List Instr) : Bool :=
  let p := Point.mk c tail
  (p.inside false true).any (fun q =>
    decide (q.ops = handler r ++ [.finish]) && coldOK q.site [.finish] r) &&
  (p.inside false false).any (fun q => decide (q.close = some ⟨c,after⟩))

def Statement.ready (l : Layout) (c : Site) (o : Origin) (rest : List Instr) (head : Point) :
    Statement → Bool
  | .put d x => x.ready l c (.localSet (l.addr d)::rest) [] && assignment l c d rest
  | .forget => c.ready (.nop::rest) [] && c.ready rest []
  | .jump x =>
    x.ready l c (.localSet l.pc::.br 1::rest) [] && c.ready (.br 1::rest) [] &&
    decide (c.ty l.pc = some .i64) && decide (jumpTarget c = some head) && head.site.ready head.ops []
  | .call d i xs =>
    let tail := Instr.localSet (l.addr (.reg d))::rest
    loadOK l c (.call i::tail) xs [] && c.ready tail [.i64] && assignment l c (.reg d) rest &&
      decide (c.m.signatureAt i = some (signatureOf xs.length))
  | .ret r => c.ready (.localGet (l.addr (.reg r))::.ret::rest) [] && c.ready (.ret::rest) [.i64]
  | .fail k => coldOK c rest (record l.id o k)
  | .check test k next =>
    let tail := checkTail l o k next rest
    test.ready l c (.numeric 0xa7::.branchIf .empty::tail) [] &&
      c.ready (.branchIf .empty::tail) [.i32] &&
      checkIf c tail (record l.id o k) (next.ops l o ++ rest) && next.ready l c o rest head

def Statement.continues : Statement → Bool
  | .put .. | .forget | .call .. => true
  | .check _ _ next => next.continues
  | _ => false

def walk (p : Program) (l : Layout) (head : Point) (c : Site) (b : Nat) :
    Nat → Nat → List Instr → Bool
  | 0,_,_ => false
  | fuel+1,pc,ops =>
    (BIR.Generic.fetch p.code ⟨l.id,b,pc⟩).any fun i =>
      (lower p.functions i.action).any fun stmt =>
        let emitted := stmt.ops l i.origin
        let tail := ops.drop emitted.length
        links p l i.action && decide (ops = emitted ++ tail) && stmt.ready l c i.origin tail head &&
          (stmt.continues == false || walk p l head c b fuel (pc+1) tail)

def blockOK (p : Program) (l : Layout) (head : Point) (b : Nat) :=
  (seek l.pc b (p.blocks l) head).any fun q =>
    walk p l head q.site b (p.rows l b).length 0 q.ops

def functionOK (p : Program) (m : Module) (l : Layout) :=
  (number p.functions l.id).any fun i =>
    (m.definition i).any fun f =>
      (header m f).any fun h =>
        (m.definition f.index == some f) && l.matchesFn (top m f).site &&
        (p.blocks l).contains 0 && (p.blocks l).all (blockOK p l h)

def staticOK (p : Program) (m : Module) :=
  (store m).typesOK && p.functions.all (functionOK p m)

def mounted (p : Program) (m : Module) :=
  (m.entry runName).any fun e =>
    e.valid m runName && decide (number p.functions p.entry = some e.root)

def emit (p : Program) : Option Bytes := do
  let m ← p.build
  let bytes ← serialize m
  guard (staticOK p m && mounted p m)
  return bytes

def check (p : Program) (bytes : Bytes) := decide (emit p = some bytes)

theorem emitted {p : Program} {bytes : Bytes} (h : emit p = some bytes) :
    ∃ m, p.build = some m ∧ encode m = some bytes ∧ decode bytes = some m ∧
      m.validated = true ∧ staticOK p m = true ∧ mounted p m = true := by
  obtain ⟨m,build,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bs,write,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,valid,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  obtain ⟨enc,dec,ok⟩ := roundtrip write
  unfold guard at valid
  split at valid
  · next stat => exact ⟨m,build,enc,dec,ok,Bool.and_eq_true_iff.mp stat⟩
  · contradiction

theorem binding {p : Program} {bytes other : Bytes}
    (ok : emit p = some bytes) (accepted : check p other = true) : other = bytes :=
  Option.some.inj ((of_decide_eq_true accepted).symm.trans ok)

theorem any_some {a : Option α} {f : α → Bool} (h : a.any f = true) :
    ∃ x, a = some x ∧ f x = true := by
  cases a with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

structure Linked (p : Program) (m : Module) (l : Layout) (f : Definition) (h : Point) : Prop where
  member : l ∈ p.functions
  located : header m f = some h
  valid : (m.definition f.index == some f) = true
  layout : l.matchesFn (top m f).site = true
  initial : (p.blocks l).contains 0 = true
  blocks : (p.blocks l).all (blockOK p l h) = true

theorem linked {p : Program} {m : Module} {l : Layout} {i : Nat}
    (ok : staticOK p m = true) (mem : l ∈ p.functions) (index : number p.functions l.id = some i) :
    ∃ f h, m.definition i = some f ∧ Linked p m l f h := by
  obtain ⟨j,num,a⟩ := any_some (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem)
  cases Option.some.inj (num.symm.trans index)
  obtain ⟨f,defn,b⟩ := any_some a
  obtain ⟨h,head,c⟩ := any_some b
  simp only [Bool.and_eq_true_iff] at c
  exact ⟨f,h,defn,mem,head,c.1.1.1,c.1.1.2,c.1.2,c.2⟩

end Oath.Wasm.Structural
