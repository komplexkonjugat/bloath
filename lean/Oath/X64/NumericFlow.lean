import Oath.X64.NumericSource

namespace Oath.X64.Structural.Numeric
open Oath.BIR.Generic (Config Wide)
open Oath.Ground (Path Eventually must)
set_option backward.match.sparseCases false

def Channel.read (m : Machine) : Channel → Option Nat
  | .integer r => m.core.regs.read r
  | .vector _ r => some (m.vec r).low.val
  | .stack i => do m.core.mem.load ((← m.core.regs.read GP.rsp)+8+8*i) 8

def inputs (m : Machine) : List Input → List Nat → Bool
  | [],[] => true
  | a::ps,x::xs => (a.channel.read m).any (fun b => b%2^a.width == x) && inputs m ps xs
  | _,_ => false

def prepare (base : Nat) (p : Plan) (t : Binary) (h : Host) : Option Context := do
  let sig ← p.signatures.lookup p.program.entry
  let sp ← h.start.core.regs.read GP.rsp
  let stop ← h.start.core.mem.load sp 8
  let e : Image := ⟨p.program,base,t.toText,h.tls,h.start,stop⟩
  let bs := t.listing.bytes
  let count := (sig.params.filter (fun a => a.channel matches .stack _)).length
  guard (h.start.core.pc = base ∧ (stop < base ∨ base+bs.length ≤ stop) ∧
    h.start.core.mem.window base bs.length = bs ∧ e.label base = some (.entry p.program.entry) ∧
    Storage.regions ⟨sp,8+8*count⟩ h.tls.block (Storage.codeArea e) [] = true ∧
    p.exportFn.valid .linux (h.args.map .word) = true ∧ inputs h.start sig.params h.args = true)
  let a ← openFrame e h.start p.program.entry
  guard (Storage.isolated e [] a)
  return ⟨p,e,t,sig⟩

structure Prepared (base : Nat) (p : Plan) (t : Binary) (h : Host) (ctx : Context) : Prop where
  plan : ctx.plan = p
  program : ctx.image.program = p.program
  text : ctx.image.code = t.toText
  binary : ctx.binary = t
  start : ctx.image.start = h.start
  tls : ctx.image.tls = h.tls
  signature : p.signatures.lookup p.program.entry = some ctx.signature
  pc : h.start.core.pc = base
  code : h.start.core.mem.Executable base t.listing.bytes
  valid : p.exportFn.valid .linux (h.args.map .word) = true
  arguments : inputs h.start ctx.signature.params h.args = true
  frame : ∃ a, openFrame ctx.image h.start p.program.entry = some a ∧
    Storage.isolated ctx.image [] a = true

theorem prepared (ok : prepare base p t h = some ctx) : Prepared base p t h ctx := by
  obtain ⟨_,sig,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp only [guard] at ok
  split at ok
  · next valid =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,frame,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next iso =>
      cases ok
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,sig,valid.1,
        ByteMap.window_exec (valid.2.2.1.trans (List.append_nil _).symm),
        valid.2.2.2.2.2.1,valid.2.2.2.2.2.2,_,frame,iso⟩
    · contradiction
  · contradiction

def extra (ctx : Context) (m : Machine) :=
  (readSpecial (m.core.mem.window m.core.pc 15)).any fun op =>
    ctx.binary.pieces.any fun
      | .extra pc name => decide (pc = m.core.pc ∧ name = op)
      | _ => false

-- A supplemental instruction can neither push nor pop a frame. Calls
-- and all returns pass through the ordinary instruction monitor.
def stack (ctx : Context) (c : Cursor) (out : Machine) : Option Frames :=
  if c.machine.core.mem.fetch c.machine.core.pc |>.isSome then
    frames ctx.image c.frames c.machine out
  else if extra ctx c.machine then some c.frames else none

def Fetched (ctx : Context) (m : Machine) :=
  (∃ l ∈ ctx.image.code.lines, l.pc = m.core.pc ∧ m.core.mem.fetch m.core.pc = some l.inst) ∨
  (∃ op, Piece.extra m.core.pc op ∈ ctx.binary.pieces ∧
    readSpecial (m.core.mem.window m.core.pc 15) = some op ∧ m.core.mem.Executable m.core.pc op.bytes)

theorem fetched (ok : stack ctx c out = some xs) : Fetched ctx c.machine := by
  unfold stack at ok
  split at ok
  · obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨code,l,mem,pc,rfl⟩ := current_line read
    exact .inl ⟨l,mem,pc,code⟩
  · split at ok
    · next h =>
      obtain ⟨op,read,valid⟩ := (Option.any_eq_true _ _).mp h
      obtain ⟨piece,mem,matchOp⟩ := List.any_eq_true.mp valid
      cases piece with
      | line => contradiction
      | extra pc name =>
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true matchOp
        refine .inr ⟨_,mem,read,?_⟩
        obtain ⟨⟨_,_⟩,raw,hit⟩ := Option.bind_eq_some_iff.mp read
        have bytes := (Fields.codec.exactBytes raw).2
        rw [special_exact hit] at bytes
        exact ByteMap.window_exec bytes
    · contradiction

def protectedState (ctx : Context) (m : Machine) (xs : Frames) :=
  let e := ctx.image
  decide (m.core.regs.read GP.r10 = some (e.tls.block.base+e.tls.code) ∧
    m.mxcsr/64 = e.start.mxcsr/64 ∧ e.start.core.regs.preserved m.core.regs = true ∧
    xs.stack.all (Storage.isolated e []) = true)

def finish (ctx : Context) (c : Cursor) : Option Result := do
  let r ← Structural.finish ctx.image c.frames c.machine c.source
  guard (protectedState ctx c.machine c.frames)
  guard (ctx.signature.result.all fun f =>
    decide (SysV.Result.xmm0.read r.out f.width = r.out.core.regs.read GP.rax))
  return r

structure Exit (ctx : Context) (i : Config) (r : Result) : Prop extends Structural.Exit ctx.image i r where
  r10 : r.out.core.regs.read GP.r10 = some (ctx.image.tls.block.base+ctx.image.tls.code)
  float : ∀ f, ctx.signature.result = some f →
    SysV.Result.xmm0.read r.out f.width = r.out.core.regs.read GP.rax

theorem finished (ok : finish ctx c = some r) : r.out = c.machine ∧ Exit ctx c.source r := by
  obtain ⟨_,halt,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨eq,exit⟩ := Structural.finished halt
  simp only [guard] at ok
  split at ok
  · next good =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next result =>
      cases ok
      refine ⟨eq,exit,eq.symm ▸ (of_decide_eq_true good).1,?_⟩
      intro f h
      rw [h] at result
      exact of_decide_eq_true result
    · contradiction
  · contradiction

def boundary (ctx : Context) (m : Machine) :=
  (ctx.image.site m.core.pc).isSome || m.core.pc == ctx.image.stop

def current (ctx : Context) (c : Cursor) :=
  (ctx.image.site c.machine.core.pc).all (cut ctx c)

-- Do not charge a source tick for the prologue. A row is in flight
-- from the first instruction at its site until control reaches the
-- next site or the host return PC, including a complete trap unwind.
def update (ctx : Context) (bound : Nat) (c : Cursor) (out : Machine) : Option Cursor := do
  guard (c.machine.core.pc ≠ ctx.image.stop ∧ current ctx c = true ∧ c.left ≤ bound)
  let xs ← stack ctx c out
  guard (protectedState ctx out xs)
  let started := c.started || (ctx.image.site c.machine.core.pc).isSome
  if started && boundary ctx out then
    return ⟨⟨out,← commit ctx.plan out c.source,xs,bound⟩,true⟩
  guard (0 < c.left)
  return ⟨⟨out,c.source,xs,c.left-1⟩,started⟩

def Edge (ctx : Context) (bound : Nat) (c d : Cursor) :=
  Step c.machine d.machine ∧ update ctx bound c d.machine = some d

structure Transition (ctx : Context) (bound : Nat) (c d : Cursor) : Prop where
  live : c.machine.core.pc ≠ ctx.image.stop
  bounded : c.left ≤ bound
  read : Fetched ctx c.machine
  site : ∀ k, ctx.image.site c.machine.core.pc = some k → cut ctx c k = true
  stack : Numeric.stack ctx c d.machine = some d.frames
  r10 : d.machine.core.regs.read GP.r10 = some (ctx.image.tls.block.base+ctx.image.tls.code)
  controls : d.machine.mxcsr/64 = ctx.image.start.mxcsr/64
  saved : ctx.image.start.core.regs.preserved d.machine.core.regs = true
  isolated : d.frames.stack.all (Storage.isolated ctx.image []) = true
  source : (d.source = c.source ∧ d.left < c.left) ∨
    (Wide ctx.plan.program.code c.source d.source ∧ d.left = bound)

variable {bound : Nat}

theorem updated (ok : update ctx bound c out = some d) : d.machine = out ∧ Transition ctx bound c d := by
  simp only [update,guard] at ok
  split at ok
  · next valid =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,st,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next good =>
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r,csr,saved,iso⟩ := of_decide_eq_true good
      have here : ∀ k, ctx.image.site c.machine.core.pc = some k → cut ctx c k = true := by
        intro k pc
        have h := valid.2.1
        rw [current,pc] at h
        exact h
      split at ok
      · obtain ⟨_,src,ok⟩ := Option.bind_eq_some_iff.mp ok
        cases ok
        exact ⟨rfl,valid.1,valid.2.2,fetched st,here,st,r,csr,saved,iso,.inr ⟨committed src,rfl⟩⟩
      · split at ok
        · next pos =>
          cases ok
          exact ⟨rfl,valid.1,valid.2.2,fetched st,here,st,r,csr,saved,iso,.inl ⟨rfl,Nat.sub_lt pos (by decide)⟩⟩
        · contradiction
    · contradiction
  · contradiction

theorem transition (ok : Edge ctx bound c d) : Transition ctx bound c d := (updated ok.2).2

def link (ctx : Context) (bound : Nat) : Ground.Link (Edge ctx bound) (Wide ctx.plan.program.code) where
  rel c i := c.source = i
  rank c _ := c.left
  next h step := by
    cases h
    rcases (transition step).source with ⟨eq,drop⟩|⟨src,_⟩
    · exact ⟨0,_,.nil,eq,fun _ => drop⟩
    · exact ⟨1,_,.more .nil src,rfl,fun z => False.elim (Nat.succ_ne_zero _ z)⟩

end Oath.X64.Structural.Numeric
