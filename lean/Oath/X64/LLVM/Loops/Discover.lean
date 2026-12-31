import Oath.X64.LLVM.Loops.Interface

/- Discovery only proposes a cut. Re-run both sides, including the
   peeled prefix, after inferring live registers. In particular equal
   initializers do not establish which register carries an induction
   variable. Check every possible assignment against every back edge. -/
namespace Oath.X64.LLVM.Loops
open Oath.BIR (Loc)
open Oath.BIR.Generic (Code)
open Oath.X64.LLVM.Target (File Image Value)
set_option backward.match.sparseCases false

structure Guard where
  body : Nat
  left : Nat
  right : Nat

def guardAt (p : Code) (site : BIR.Generic.Site) : Option Guard := do
  let ins : Nat → Option BIR.Generic.Action :=
    fun k => (BIR.Generic.fetch p {site with pc := site.pc-k}).map (·.action)
  let some (.branch test body _) := ins 0 | none
  let some (.binary d ⟨_,false⟩ 23 x y) := ins 1 | none
  let some (.copy (.reg j) (.slot right) false) := ins 2 | none
  let some (.copy (.reg i) (.slot left) false) := ins 3 | none
  guard (site.pc ≥ 3 && d == test && x == i && y == j)
  return ⟨body,left,right⟩

def guards (p : Code) (id : Nat) := p.filterMap fun (s,i) =>
  if s.definition == id && (i.action matches .branch ..) then guardAt p s else none

def targets (e : Image) :=
  let back := e.lines.filterMap fun l => match l.edge with
    | .branch p => if p < l.pc then some p else none
    | _ => none
  let forward := e.lines.filterMap fun l => match l.edge,l.inst.operation.name with
    | .branch p,.jmp => if l.pc < p then some p else none
    | _,_ => none
  (back ++ forward).eraseDups

-- Count both unrolled page decrements and the distance in a counted
-- probe loop. This is only a reservation estimate. The checker executes
-- each decrement, touch, comparison and branch with the real offsets.
def pages (e : Image) : Nat :=
  let (unrolled,counted) := e.lines.foldl (fun (n,k) l =>
    match l.inst.operation.name,l.inst.operation.operands with
    | .sub,[.reg i 64 false,.imm x w] =>
      let bytes := (Word.signed w x).toNat
      if i == 4 then (n + (bytes == Probe.page).toNat,k)
      else (n,max k (bytes / Probe.page))
    | _,_ => (n,k)) (0,0)
  max unrolled counted

-- Full pages include the loop distance. Count every static push, every
-- other positive RSP decrement and one transient CALL slot separately.
def bottom (e : Image) : Int :=
  let tail : Nat := e.lines.foldl (fun n l =>
    match l.inst.operation.name,l.inst.operation.operands with
    | .push,_ => n+8
    | .sub,[.reg 4 64 false,.imm x w] =>
      let bytes := (Word.signed w x).toNat
      if bytes == Probe.page then n else n+bytes
    | _,_ => n) 8
  0 - Int.ofNat (max Probe.page (pages e * Probe.page + tail))

def allowance (e : Image) := Target.budget e + 4*pages e

structure Carry where
  slot : Nat
  index : Nat
  width : Nat

def Carry.term (v : Carry) := Expr.arg v.index v.width
def Carry.value (v : Carry) : Value :=
  if v.width < 32 then .input v.term v.width else .word v.term

def variables (m : BIR.Generic.V31.Module) (fn : BIR.Generic.V31.Function)
    (g : Interface) (s : Store) : Option (List Carry) := do
  let locals := s.words.filterMap fun (loc,_) => match loc with
    | .slot i => if g.words.any (fun p => p.1 == i) then none else some i
    | _ => none
  locals.zipIdx.mapM fun (i,k) => do
    let slot ← BIR.Generic.V31.nth fn.slots i
    let .number t ← BIR.Generic.V31.nth m.types slot.ty | none
    guard ([8,16,32,64].contains t.bits)
    return ⟨i,g.fresh+k,t.bits⟩

def abstractStore (g : Interface) (s : Store) (vs : List Carry) : Store :=
  {s with words := (vs.map fun v => (Loc.slot v.slot,v.term)) ++ bindings g.words}

def invariant (test : Guard) (s : Store) (fs : Facts) : Option Facts := do
  let x ← s.get (.slot test.left)
  let y ← s.get (.slot test.right)
  let tail := match s.area with
    | .slice _ n => .le y n :: fs.drop 1
    | _ => fs.drop 1
  return .lt x y :: tail

def assign (θ : Sub) (f : File) (check : File → Option Loop) :
    List Carry → List Nat → File → Option Loop
  | [],_,out => check out
  | v::vs,rs,out =>
    rs.findSome? fun i => do
      guard (i != 4)
      -- A truncated slice length can stay in the original 64-bit
      -- register until the first 32-bit read in the rotated body.
      let a := if fits θ (f.gp i) v.value then v.value else .input v.term v.width
      guard (fits θ (f.gp i) a)
      assign θ f check vs (rs.erase i) (out.set i a)

-- Forget scratch registers that change across any path. This widening
-- can only remove information: the resulting file is checked afresh.
def thin (p : Code) (id : Nat) (e : Image) (a : ABI) (d : Loop) : Option Loop := do
  let x := d.body
  let rs ← segment p id x.store.block p.length x.cursor
  let mut stable := List.range 16
  for r in rs do
    if let .run s := r.next then
      let .run f ← leg e a d x r | none
      let θ := d.bind s
      stable := stable.filter fun i => fits θ (f.file.gp i) (x.file.gp i)
  let next := {x.file with regs := fun i => if stable.contains i then x.file.regs i else .unknown}
  return {d with body := {x with file := next}}

def both (p : Code) (id : Nat) (e : Image) (g : Interface) (stale : Bool) (d : Loop) :=
  accepts p id e g.abi d d.body && accepts p id e g.abi d (g.seed e stale)

def guess (m : BIR.Generic.V31.Module) (fn : BIR.Generic.V31.Function)
    (g : Interface) (e : Image) (stale : Bool) (test : Guard) (r : Row) (pc : Nat) : Option Loop := do
  let .run s := r.next | none
  let .run f ← travel e g.abi (context (bottom e) r) pc (allowance e) ((g.seed e stale).start r) | none
  guard (f.events.isEmpty && !f.probe)
  let vs ← variables m fn g s
  let store := abstractStore g s vs
  let fs ← invariant test store r.facts
  let slots := vs.map fun v => (v.index,Loc.slot v.slot)
  let d : Loop := ⟨⟨store,fs,g.fresh+vs.length,f.file,f.base,f.probed⟩,slots,bottom e,allowance e⟩
  let p := m.image.code
  assign (d.bind s) f.file (fun file => do
    let candidate ← thin p m.entry e g.abi {d with body := {d.body with file}}
    Option.guard (both p m.entry e g stale) candidate) vs (List.range 16) f.file

def discover (m : BIR.Generic.V31.Module) (g : Interface) (e : Image) (stale : Bool) : Option Loop := do
  let f ← m.frames.find? (·.fn.id == m.entry)
  let p := m.image.code
  let x := g.seed e stale
  (guards p m.entry).findSome? fun test => do
    let rs ← segment p m.entry test.body p.length x.cursor
    let r ← rs.find? fun r => r.next matches .run _
    (targets e).findSome? (guess m f.fn g e stale test r)

def certify (m : BIR.Generic.V31.Module) (g : Interface) (e : Image) (stale : Bool) : Option Loop := do
  let d ← discover m g e stale
  Option.guard (fun d => decide (d.lo = bottom e) && both m.image.code m.entry e g stale d) d

theorem certified (ok : certify m g e stale = some d) :
    d.lo = bottom e ∧ accepts m.image.code m.entry e g.abi d d.body ∧
      accepts m.image.code m.entry e g.abi d (g.seed e stale) := by
  obtain ⟨_,_,pass⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,test⟩ := Option.guard_eq_some_iff.mp pass
  simpa only [both,Bool.and_eq_true,decide_eq_true_eq] using test

end Oath.X64.LLVM.Loops
