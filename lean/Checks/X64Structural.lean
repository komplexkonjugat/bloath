import Oath.X64.Flow

namespace Checks.X64Structural
open Oath.X64 Oath.X64.Structural
open Oath.BIR.Generic (Action Code Binding Integer)
set_option backward.match.sparseCases false

def base := 0x10000
def sp := 0x100008
def tls : TrapSlots := ⟨⟨0x2000,0x6b0⟩,0x488,0x434,0x430⟩

def host (text : Text) (args : List Nat) : Host :=
  let stack : ByteMap := ⟨fun p =>
    if 0x80000 ≤ p && p < sp+8 then some ⟨0xa5,true,true,false⟩
    else if 0x2000 ≤ p && p < 0x26b0 then some ⟨0,true,true,false⟩ else none⟩
  let stack := stack.install sp #[0x21,0x43,0,0,0,0,0,0] true true false
  let stack := stack.install (sp+8) ((args.drop 6).flatMap (fun x => Codec.emit x 8)).toArray
    true true false
  let mem := stack.install base text.listing.bytes.toArray true false true
  let regs := Regs.saved.foldl (fun r i => r.write i 64 (0x1234+i.val)) Regs.zero
  let regs := (SysV.integers.zip args).foldl (fun r (i,x) => r.write i 64 x) regs
  let regs := (regs.write GP.rsp 64 sp).write GP.r10 64 (tls.block.base+tls.code)
  ⟨tls,{core := {pc := base,regs,mem}},args⟩

def block (fn idx : Nat) (xs : List Action) : Code :=
  xs.zipIdx.map fun (a,n) => (⟨fn,idx,n⟩,{action := a})

def param (x slot w : Nat) : Binding := ⟨.reg x,[],slot,.leaf (.word w)⟩

def u8 : Integer := ⟨8,false⟩

-- A real back edge through CALL. The callee observes the decremented
-- parameter, whereas the caller still needs its original input on RET.
def sum (last : Action) : Program :=
  ⟨3,[⟨3,[0],[8],[8,8,1,8,8,8],8⟩],
    block 3 0 [.copy (.reg 0) (.slot 0) false,.literal 1 0,.binary 2 u8 21 0 1,.branch 2 2 1] ++
    block 3 1 [.literal 1 1,.guard (.arithmetic 3 u8 .sub 0 1) .checked,
      .direct 4 8 3 [param 3 0 8] [],.guard (.arithmetic 5 u8 .add 4 0) .checked,.ret 5] ++
    block 3 2 [last]⟩

def recursive := sum (.ret 0)

-- Two distinct loop headers and two loop-carried slots. The inner
-- body calls a second function on every iteration.
def loops : Program :=
  let inc := fun x => Action.guard (.arithmetic x u8 .add x 1) .checked
  ⟨7,[⟨2,[0],[8],[8,8,8],8⟩,⟨7,[0,1],[8,8,8,8],[8,8,8,8,1,8,8],8⟩],
    block 7 0 [.literal 0 0,.literal 1 1,.copy (.slot 2) (.reg 0) false,.jump 1] ++
    block 7 1 [.copy (.reg 2) (.slot 2) false,.copy (.reg 3) (.slot 0) false,
      .binary 4 u8 23 2 3,.branch 4 2 6] ++
    block 7 2 [.literal 5 0,.copy (.slot 3) (.reg 5) false,.jump 3] ++
    block 7 3 [.copy (.reg 5) (.slot 3) false,.copy (.reg 6) (.slot 1) false,
      .binary 4 u8 23 5 6,.branch 4 4 5] ++
    block 7 4 [.direct 0 8 2 [param 0 0 8] [],inc 5,.copy (.slot 3) (.reg 5) false,.jump 3] ++
    block 7 5 [inc 2,.copy (.slot 2) (.reg 2) false,.jump 1] ++
    block 7 6 [.ret 0] ++
    block 2 0 [.copy (.reg 0) (.slot 0) false,.literal 1 1,
      .guard (.arithmetic 2 u8 .add 0 1) .checked,.ret 2]⟩

def pair (t : Integer) (op : Action) (result : Nat := t.bits) : Program :=
  ⟨0,[⟨0,[0,1],[t.bits,t.bits],[t.bits,t.bits,result],result⟩],
    block 0 0 [.copy (.reg 0) (.slot 0) false,.copy (.reg 1) (.slot 1) false,op,.ret 2]⟩

def checkedOp (t : Integer) (op : Oath.BIR.Generic.Arithmetic) :=
  pair t (.guard (.arithmetic 2 t op 0 1) .checked)

def run (p : Program) (args : List Nat) (fuel : Nat) : Option Outcome := do
  let text ← emit base p
  let result ← verify base p text (host text args) text.lines.length fuel
  return result.answer

def fail : Program := ⟨0,[⟨0,[],[],[8],8⟩],block 0 0 [.trap 4]⟩

def self : Program := ⟨0,[⟨0,[],[],[8],8⟩],block 0 0 [.direct 0 8 0 [] [],.ret 0]⟩

theorem relative :
    fixup (2^31) 0 = some (2^31) ∧ fixup (2^31+1) 0 = none ∧
    fixup 0 (2^31-1) = some (2^31-1) ∧ fixup 0 (2^31) = none := by decide +kernel

theorem return_channel : run fail [] 12 = some (.trap 4) := by decide +kernel

-- Reach a loop header through the emitted prologue and first back edge.
-- The next real JMP is a fixed point of the complete pair of machines,
-- even though its source and target paths both make progress.
def spin : Program := ⟨0,[⟨0,[],[],[],8⟩],block 0 0 [.jump 0]⟩

def header : Option (Image × Cursor) := do
  let t ← emit base spin
  let h := host t []
  let (e,i) ← prepare base spin t h
  let a ← e.advance 3 ⟨h.start,i,{},3⟩
  let b ← e.advance 3 a
  let c ← e.advance 3 b
  return (e,← e.advance 3 c)

theorem cycle : ∃ e c, header = some (e,c) ∧ e.Safe 3 c ∧
    e.Step c.machine c.machine ∧ Source e.program c.source c.source := by
  have hit : header.isSome = true := by decide +kernel
  have same : header.bind (fun (e,c) => (e.advance 3 c).map (fun d => (e,d))) = header := by rfl
  obtain ⟨⟨e,c⟩,eq⟩ := Option.isSome_iff_exists.mp hit
  rw [eq] at same
  change (e.advance 3 c).map (fun d => (e,d)) = some (e,c) at same
  obtain ⟨v,step,heq⟩ := Option.map_eq_some_iff.mp same
  cases heq
  obtain ⟨move,_,_,silent|⟨k,pc,_,src,size,_⟩⟩ := transition step
  · exact False.elim (Nat.lt_irrefl _ silent.2.2)
  obtain ⟨_,target⟩ := move.1
  obtain ⟨_,source⟩ := src.1
  have arrive : Structural.Segment e 3 (fun _ x => x = c) c := .arrive pc rfl
  exact ⟨e,c,eq,blocks arrive (by rintro _ _ _ rfl; exact ⟨Nat.le_of_eq size,_,step,arrive⟩),
    move.2 _ target ▸ target,src.2 _ source ▸ source⟩

-- A JMP to another valid boundary still partitions. A JMP one
-- byte into the MOV does not. Both fail the source binding.
def badOffset : Bool :=
  (emit base fail).any fun t =>
    let mid := t.listing.bytes.set 15 1
    let other := t.listing.bytes.set 15 10
    (decodeStream base mid).isNone && (decodeStream base other).isSome &&
      !matchesCode base fail mid && !matchesCode base fail other

-- Regenerate independently and also run the modified instructions
-- through the monitor. Do not rely solely on a byte mismatch.
def mutation (offset : Nat) (b : UInt8) : Bool :=
  (emit base fail).any fun t =>
    let bytes := t.listing.bytes.set offset b
    (decodeStream base bytes).any fun lines =>
      let changed := {t with listing := {t.listing with bytes},lines}
      !matchesCode base fail bytes && (verify base fail changed (host changed []) 12 12).isNone

def badCode := mutation 31 4  -- MOV RDX,4 instead of 5

def droppedCall : Bool :=
  (emit base self).any fun t =>
    let bs := t.listing.bytes
    let changed := bs.take 19 ++ List.replicate 5 0x90 ++ bs.drop 24
    (t.lines.any fun l => l.pc == base+19 && decide (l.edge = .call base)) &&
      (decodeStream base changed).isSome && !matchesCode base self changed

def brokenFrame := mutation 20 0xbb && mutation 3 16 -- MOV RBX,0; SUB RSP,16

end Checks.X64Structural
