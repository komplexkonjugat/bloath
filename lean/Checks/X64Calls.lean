import Oath.X64.LLVM.Calls.Validate
import Checks.X64Vector

namespace Checks.X64Calls
open Oath.X64 Oath.X64.LLVM Oath.X64.LLVM.Calls
set_option backward.match.sparseCases false

def abi : ABI := ⟨[⟨0,32,.integer GP.rdi⟩,⟨1,64,.vector .f64 0⟩],64,true⟩

def arguments : Slots
  | .slot 0 => some (.bits (.arg 0 32))
  | .slot 1 => some (.bits (.arg 1 64))
  | _ => none

def registers :=
  let f := LLVM.Target.initial abi 0 false
  let z := Expr.arg 1 64
  let word := {abi with vector := false,width := 32}
  incoming abi f arguments && !(incoming abi (f.set 7 .unknown) arguments) &&
    !(incoming abi (f.setLane 0 64 (.arg 2 64)) arguments) && outgoing abi f z &&
    !(outgoing abi ((f.set 0 (.word z)).setLane 0 64 (.arg 0 64)) z) &&
    outgoing word (f.set 0 (f.gp 7)) (.arg 0 32) &&
    !(outgoing word (f.set 1 (f.gp 7)) (.arg 0 32))

def stack :=
  let start := LLVM.Target.initial abi 0x2000 false
  let f := {start with sp := -8}
  (Calls.push start 16 32).isNone && (Calls.push {f with sp := -4104} 16 32).isNone &&
    (Calls.push f 16 32).any fun g =>
      (Calls.pop g f).isSome && (Calls.pop g {f with pc := 0x2001}).isNone &&
      (Calls.pop (g.set 3 (.word (.lit 0))) f).isNone

def result (code : Bytes) (w x y : Nat) (csr := 0x1f80) : Option Nat := do
  let m := X64Vector.start code x y
  let .ok p := issueCPU {m with mxcsr := csr} | none
  return laneBits w (p.usual.vec 0).bits 0

-- Each ModRM change below replaces source two (XMM2) with XMM1.
-- Reading raw bits distinguishes the two zeros and detects quieting.
def second :=
  let sn := 0x7f800042
  let dn := 0x7ff0000000000042
  [0x5d,0x5f].all fun op =>
    result #[0xc5,0xf0,op,0xc2] 32 0 sn == some sn &&
    result #[0xc5,0xf0,op,0xc1] 32 0 sn == some 0 &&
    result #[0xc5,0xf3,op,0xc2] 64 0 dn == some dn &&
    result #[0xc5,0xf3,op,0xc1] 64 0 dn == some 0 &&
    result #[0xc5,0xf3,op,0xc2] 64 0 (2^63) == some (2^63)

def controls :=
  let code := #[0xc5,0xfa,0x51,0xc0]
  [0x1fc0,0x3f80,0x9f80].all fun csr => (result code 32 0 0 csr).isNone

def sum (x y z : Nat) : Record := ⟨.arithmetic 16 0,.f32,.arg x 32,.arg y 32,.arg z 32⟩
def reductions :=
  let left : Log := {rows := [sum 0 1 4,sum 4 2 5,sum 5 3 6]}
  let pair : Log := {rows := [sum 0 1 4,sum 2 3 5,sum 4 5 6]}
  let xs := [Expr.arg 1 32,.arg 2 32,.arg 3 32]
  decide (left.sum .f32 (.arg 0 32) xs = some (.arg 6 32) ∧
    pair.sum .f32 (.arg 0 32) xs = none ∧ left.sum .f32 (.lit 0) xs = none)

theorem regenerated (fail : Calls.validate bir elf name = false) :
    Calls.validate bir elf name (Calls.regenerate elf name) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,hit,_⟩ := Calls.validated ok
  rw [Calls.validate,hit] at fail
  contradiction

-- A regenerated sidecar cannot mask an actual inconsistent return.
theorem mismatch (ok : Calls.image elf name = some b.image)
    (decode : Oath.BIR.Generic.V31.decodeModule bir = some src)
    (signature : LLVM.select src name = some a)
    (init : LLVM.Arch.Installed b h a)
    (safe : Loops.Safe b (-4096) b.start.core.mem) (loaded : Loaded b)
    (path : Oath.Ground.Path (Step b.image h) {state := {cpu := b.start}} n t)
    (done : t.state.done = true)
    (bad : ¬ Agrees ⟨src,b.image,a⟩ b h t) : Calls.validate bir elf name = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨⟨s,e,g⟩,_,proof⟩ := Calls.validated yes
  cases Option.some.inj (decode.symm.trans proof.decoded)
  cases Option.some.inj (ok.symm.trans proof.file)
  cases Option.some.inj (signature.symm.trans proof.signature)
  exact bad ((proof.architectural b h rfl init safe loaded).paths n t path done)

end Checks.X64Calls
