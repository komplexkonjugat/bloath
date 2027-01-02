import Checks.Support
import Checks.X64Machine
import Checks.X64Vector

/- Fixed instruction vectors. The offline checks fetch the octets from
   executable model memory. On the native lane, independently assemble the
   named operations and compare the same defined outputs on the host. -/
namespace Checks.X64Instructions
open Oath.X64

-- RAX, RBX, carry in = 1. Ignore the undefined CF of BSF/BSR.
private def integers : List (String × Bytes × Nat × Nat × Nat × Option Bool) :=
  [("adcq %%rbx, %%rax",#[0x48,0x11,0xd8],17,5,23,some false),
   ("sbbq %%rbx, %%rax",#[0x48,0x19,0xd8],5,7,2^64-3,some true),
   ("decq %%rax",#[0x48,0xff,0xc8],17,0,16,some true),
   ("cltq",#[0x48,0x98],0x80000007,0,0xffffffff80000007,some true),
   ("notq %%rax",#[0x48,0xf7,0xd0],0x53,0,2^64-0x54,some true),
   ("negq %%rax",#[0x48,0xf7,0xd8],23,0,2^64-23,some true),
   ("btq %%rbx, %%rax",#[0x48,0x0f,0xa3,0xd8],0x52,3,0x52,some false),
   ("btsq %%rbx, %%rax",#[0x48,0x0f,0xab,0xd8],0x52,3,0x5a,some false),
   ("btrq %%rbx, %%rax",#[0x48,0x0f,0xb3,0xd8],0x52,4,0x42,some true),
   ("rolq %%rax",#[0x48,0xd1,0xc0],2^63+5,0,11,some true),
   ("rorq %%rax",#[0x48,0xd1,0xc8],13,0,2^63+6,some true),
   ("rclq %%rax",#[0x48,0xd1,0xd0],5,0,11,some false),
   ("rcrq %%rax",#[0x48,0xd1,0xd8],12,0,2^63+6,some false),
   ("bsfq %%rbx, %%rax",#[0x48,0x0f,0xbc,0xc3],23,0x120,5,none),
   ("bsrq %%rbx, %%rax",#[0x48,0x0f,0xbd,0xc3],23,0x120,8,none),
   ("tzcntq %%rbx, %%rax",#[0xf3,0x48,0x0f,0xbc,0xc3],23,0x120,5,some false)]

private def lanes (a b c d : Nat) := a + 2^32*(b + 2^32*(c + 2^32*d))

-- XMM0, XMM2 and expected XMM0. For comparisons also check CF, PF, ZF.
private def vectors : List (String × Bytes × Nat × Nat × Nat × Option Nat) :=
  let a := lanes 0x41000000 0x40800000 0x40400000 0xc1000000  -- 8, 4, 3, -8
  let b := lanes 0x40000000 0x41000000 0x3f800000 0x40800000  -- 2, 8, 1, 4
  let x := 0x3f00 * 2^64 + 0x5a
  let y := 0x0ff0 * 2^64 + 0x3c
  let xor := 0x30f0 * 2^64 + 0x66
  let union := 0x3ff0 * 2^64 + 0x7e
  let six := 0x4018000000000000
  let two := 0x4000000000000000
  let all := 0xffffffff
  [("mulsd",#[0xf2,0x0f,0x59,0xc2],six,two,0x4028000000000000,none),
   ("comiss",#[0x0f,0x2f,0xc2],b,a,b,some 1),
   ("comisd",#[0x66,0x0f,0x2f,0xc2],six,six,six,some 4),
   ("xorpd",#[0x66,0x0f,0x57,0xc2],x,y,xor,none),
   ("pxor",#[0x66,0x0f,0xef,0xc2],x,y,xor,none),
   ("andpd",#[0x66,0x0f,0x54,0xc2],x,y,0x0f00*2^64+0x18,none),
   ("orps",#[0x0f,0x56,0xc2],x,y,union,none),
   ("orpd",#[0x66,0x0f,0x56,0xc2],x,y,union,none),
   ("movdqa",#[0x66,0x0f,0x6f,0xc2],x,y,y,none),
   ("movupd",#[0x66,0x0f,0x10,0xc2],x,y,y,none),
   ("movapd",#[0x66,0x0f,0x28,0xc2],x,y,y,none),
   ("subss",#[0xf3,0x0f,0x5c,0xc2],a,b,a-0x41000000+0x40c00000,none),
   ("divss",#[0xf3,0x0f,0x5e,0xc2],a,b,a-0x41000000+0x40800000,none),
   ("subps",#[0x0f,0x5c,0xc2],a,b,lanes 0x40c00000 0xc0800000 0x40000000 0xc1400000,none),
   ("divps",#[0x0f,0x5e,0xc2],a,b,lanes 0x40800000 0x3f000000 0x40400000 0xc0000000,none),
   ("minps",#[0x0f,0x5d,0xc2],a,b,lanes 0x40000000 0x40800000 0x3f800000 0xc1000000,none),
   ("cmpps $1,",#[0x0f,0xc2,0xc2,1],a,b,lanes 0 all 0 all,none),
   ("cmpps $6,",#[0x0f,0xc2,0xc2,6],a,b,lanes all 0 all 0,none)]

private def flags (f : Flags) : Option Nat := do
  return (← f.cf).toNat + 2*(← f.pf).toNat + 4*(← f.zf).toNat

private def wide (x : Nat) := s!"W({x/2^64}ULL,{x%2^64}ULL)"

private def native : IO Unit := IO.FS.withTempDir fun dir => do
  let src := dir / "cases.c"
  let app := dir / "cases"
  let mut body := ""
  for (op,_,a,b,z,cf) in integers do
    let c := (cf.map Bool.toNat).getD 2
    body := body ++ s!"I(\"{op}\", {a}ULL, {b}ULL, {z}ULL, {c});\n"
  for (op,_,a,b,z,f) in vectors do
    body := body ++ s!"V(\"{op}\", {wide a}, {wide b}, {wide z}, {f.getD 8});\n"
  IO.FS.writeFile src (r#"
#include <signal.h>
#include <stdint.h>
typedef unsigned __int128 word;
#define W(h,l) (((word)(h)<<64) | (l))
#define I(op,a,b,z,cf) do { \
    uint64_t x = a; unsigned char c; \
    __asm__ volatile ("stc; " op "; setc %1" : "+a"(x), "=qm"(c) : "b"(b) : "cc"); \
    if (x != (z) || ((cf) != 2 && c != (cf))) return __LINE__; \
} while (0)
#define V(op,a,b,z,f) do { \
    word x = a, y = b; unsigned char c, p, e; \
    __asm__ volatile ("movdqu %4, %%xmm0; movdqu %5, %%xmm2; " op " %%xmm2, %%xmm0;" \
        "setc %1; setp %2; setz %3; movdqu %%xmm0, %0" \
        : "=m"(x), "=q"(c), "=q"(p), "=q"(e) : "m"(x), "m"(y) : "cc","xmm0","xmm2"); \
    if (x != (z) || ((f) != 8 && c+2*p+4*e != (f))) return __LINE__; \
} while (0)
static volatile sig_atomic_t caught;
static void stop(int sig) { caught = sig; }
int main(void) {
    signal(SIGTRAP, stop);
    __asm__ volatile ("int3");
    if (caught != SIGTRAP) return 1;
"# ++ body ++ "return 0;\n}\n")
  discard <| IO.Process.run {cmd := "cc",args := #["-O2","-Wall","-Werror",src.toString,"-o",app.toString]}
  discard <| IO.Process.run {cmd := app.toString}

def tests : IO Unit := do
  require "int3" (X64Machine.failed (X64Machine.start #[0xcc]).step .breakpoint)
  for (op,code,a,b,z,cf) in integers do
    let s := ((X64Machine.start code).put GP.rax a).put GP.rbx b
    require op ((State.step {s with flags := {cf := some true}}).toOption.any fun t =>
      t.pc == s.pc+code.size && t.regs.read GP.rax == some z && cf.all (fun c => t.flags.cf == some c))
  for (op,code,a,b,z,f) in vectors do
    let s := (X64Vector.start code 0 b).put 0 true 256 a
    require op (s.step.any fun t => t.core.pc == s.core.pc+code.size &&
      (t.vec 0).bits == z && f.all (fun n => flags t.core.flags == some n))
  let live := (← IO.getEnv "OATH_X64_LLVM") == some "1"
  if live then native
  let via := if live then " against hardware" else ""
  IO.println s!"Checked INT3, {integers.length} integer and {vectors.length} SSE instructions{via}"

end Checks.X64Instructions
