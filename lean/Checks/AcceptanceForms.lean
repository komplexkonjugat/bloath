import Checks.X64Tests
import Checks.AcceptanceCoverage

/- An independent Intel-syntax catalogue. A form distinguishes mnemonic
   (including condition), legacy/VEX, operand order, register class,
   memory and encoded widths. Register numbers, displacements, literal
   values and SIB choices are examples, not additional forms. Run every
   distinct encoding produced by either assembler on the native lane.
   OATH_X64_LLVM=1 enables this test. Set OATH_X64_FORMS_REPORT to a
   filename to retain the per-form witnesses and the CPU and seed data. -/
namespace Checks.Acceptance.Forms
open Oath.X64
set_option backward.match.sparseCases false

private def conditions := ["o","no","b","ae","e","ne","be","a","s","ns","p","np","l","ge","le","g"]

private def integers : Array String := Id.run do
  let mut rows : Array String := #[
    "nop","xchg ax,ax","nop dword ptr [rax]","nop word ptr [rax+rcx]",
    "endbr64","xchg al,ah","mov ah,bl","movsx eax,ah","movzx eax,ah",
    "mov rax,0x1234567887654321","movsxd rax,ebx","movsxd rax,dword ptr [rsi]",
    "lea rax,[rbx+4*rcx-8]","lea r8d,[rbx+2*rcx+257]","lea ax,[rbx+rcx]",
    "mov r8d,[rsi+rcx*4-4]","mov r9,[rsi+8]","cbw","cwde","cdqe","cwd","cdq","cqo",
    "lea rax,[4*rcx]","lea rax,[rbx+8]","lea eax,[rbx+8]","mov rax,[rip-15]",
    "or byte ptr [rsi+rcx],bl","mov byte ptr [rsi+rcx],al","movzx eax,byte ptr [rsi+rcx]",
    "mov rax,[rsi+rcx*8]","mov [rsi+rcx*4],eax","mov [rsi+rcx*8],rax",
    "cmp dword ptr [rsi+rcx*4],eax","add r10,qword ptr fs:[0]",
    "push r8; pop rax","push 42; pop rbx","push -257; pop r8",
    "push qword ptr [rsi]; pop rax","push rax; pop qword ptr [rsi]",
    "push rbp; mov rbp,rsp; push rax; leave",
    "call 1f; jmp 2f; 1: inc rax; ret; 2:",
    "push rax; call 1f; jmp 2f; 1: inc rbx; ret 8; 2:",
    "lea rdx,[rip+1f]; call rdx; jmp 2f; 1: inc rax; ret; 2:",
    "lea rdx,[rip+1f]; mov [rsi],rdx; call qword ptr [rsi]; jmp 2f; 1: inc rbx; ret; 2:",
    "lea rdx,[rip+1f]; jmp rdx; inc rax; 1:",
    "lea rdx,[rip+1f]; mov [rsi],rdx; jmp qword ptr [rsi]; inc rax; 1:",
    "call qword ptr [rip-14]; jmp 1f; inc rax; ret; 1:",
    "jmp qword ptr [rip-14]; inc al; inc rbx",
    "jmp 1f; .fill 129,1,0x90; 1:","ud2","int3","div rdx"]
  for cc in conditions do
    rows := rows.push s!"set{cc} al" |>.push s!"set{cc} byte ptr [rsi]"
    rows := rows.push s!"j{cc} 1f; inc rax; 1:"
    rows := rows.push s!"j{cc} 1f; inc rax; jmp 1f; .fill 129,1,0x90; 1:"
  for (a,b,c,mem) in [("al","bl","cl","byte"),("ax","bx","cx","word"),
      ("eax","ebx","ecx","dword"),("rax","rbx","rcx","qword")] do
    let m := s!"{mem} ptr [rsi]"
    for op in ["mov","add","adc","sub","sbb","and","or","xor","cmp","test","xchg"] do
      rows := rows.push s!"{op} {a},{b}" |>.push s!"{op} {m},{b}"
      if op != "test" && op != "xchg" then rows := rows.push s!"{op} {a},{m}"
      if op != "xchg" then
        rows := rows.push s!"{op} {a},7" |>.push s!"{op} {m},7"
        if a != "al" then rows := rows.push s!"{op} {a},513" |>.push s!"{op} {m},513"
    for src in [b,m] do
      for op in ["inc","dec","neg","not","mul","imul","div","idiv"] do
        rows := rows.push s!"{op} {src}"
      for op in ["rol","ror","rcl","rcr","shl","shr","sar"] do
        for count in ["1","3","cl"] do rows := rows.push s!"{op} {src},{count}"
      if a == "al" then continue
      for op in ["shld","shrd"] do
        for count in ["5","cl"] do rows := rows.push s!"{op} {src},{a},{count}"
      for op in ["bt","bts","btr","btc"] do
        rows := rows.push s!"{op} {src},{c}" |>.push s!"{op} {src},2"
      for cc in conditions do rows := rows.push s!"cmov{cc} {a},{src}"
      for op in ["bsf","bsr","imul"] do rows := rows.push s!"{op} {a},{src}"
      rows := rows.push s!"imul {a},{src},-9" |>.push s!"imul {a},{src},-513"
      if a == "ax" then continue
      for op in ["popcnt","lzcnt","tzcnt","blsi","blsr","blsmsk"] do
        rows := rows.push s!"{op} {a},{src}"
      for op in ["andn","pext","pdep"] do rows := rows.push s!"{op} {a},{c},{src}"
      for op in ["shlx","shrx","sarx","bzhi"] do rows := rows.push s!"{op} {a},{src},{c}"
      let ctl := if a == "eax" then "r9d" else "r9"
      rows := rows.push s!"bextr {a},{src},{ctl}" |>.push s!"rorx {a},{src},5"
      rows := rows.push s!"mov edx,7; mulx {a},{c},{src}"
    if a != "al" then
      for op in ["movzx","movsx"] do
        rows := rows.push s!"{op} {a},bl" |>.push s!"{op} {a},byte ptr [rsi]"
        if a != "ax" then rows := rows.push s!"{op} {a},bx" |>.push s!"{op} {a},word ptr [rsi]"
      if a != "ax" then rows := rows.push s!"bswap {a}"
  return rows

private def vectors : Array String := Id.run do
  let mut rows : Array String := #["vzeroall","vzeroupper","vextractf128 xmm0,ymm2,1",
    "vextractf128 xmmword ptr [rsi],ymm2,1","vmovddup xmm0,qword ptr [rsi]",
    "vbroadcastsd ymm0,qword ptr [rsi]","vinsertps xmm0,xmm1,dword ptr [rsi],16",
    "vmovshdup xmm0,xmm2","vshufpd xmm0,xmm2,xmm2,1","vucomiss xmm0,dword ptr [rip-16]",
    "vucomisd xmm0,qword ptr [rip-16]"]
  for sz in ["ss","sd"] do
    rows := rows.push s!"vsqrt{sz} xmm0,xmm0,xmm0"
    for mode in [9,10,11] do rows := rows.push s!"vround{sz} xmm0,xmm0,xmm0,{mode}"
  for r in ["xmm","ymm"] do
    for op in ["add","sub","mul","div","min","max"] do
      rows := rows.push s!"v{op}pd {r}0,{r}1,{r}2"
  for v in ["","v"] do
    let dst := if v.isEmpty then "xmm0" else "xmm0,xmm1"
    for (sz,mem,other) in [("ss","dword","sd"),("sd","qword","ss")] do
      let m := s!"{mem} ptr [rsi]"
      rows := rows.push s!"{v}mov{sz} {dst},xmm2" |>.push s!"{v}mov{sz} xmm0,{m}"
      rows := rows.push s!"{v}mov{sz} {m},xmm0"
      for src in ["xmm2",m] do
        for op in ["add","sub","mul","div"] do rows := rows.push s!"{v}{op}{sz} {dst},{src}"
        if sz == "sd" then
          for op in ["min","max"] do rows := rows.push s!"{v}{op}sd {dst},{src}"
        for op in ["comi","ucomi"] do rows := rows.push s!"{v}{op}{sz} xmm0,{src}"
        rows := rows.push s!"{v}cvt{sz}2{other} {dst},{src}"
        for reg in ["eax","rax"] do rows := rows.push s!"{v}cvtt{sz}2si {reg},{src}"
      for src in ["ebx","rbx","dword ptr [rsi]","qword ptr [rsi]"] do
        rows := rows.push s!"{v}cvtsi2{sz} {dst},{src}"
    for (op,reg,width) in [("movd","ebx","dword"),("movq","rbx","qword")] do
      for src in [reg,s!"{width} ptr [rsi]"] do
        rows := rows.push s!"{v}{op} xmm0,{src}" |>.push s!"{v}{op} {src},xmm0"
    rows := rows.push s!"{v}movq xmm0,xmm2"
    for r in (if v.isEmpty then ["xmm"] else ["xmm","ymm"]) do
      let d := s!"{r}0"
      let srcReg := s!"{r}2"
      let m := s!"{r}word ptr [rsi]"
      let args := if v.isEmpty then d else s!"{d},{r}1"
      for op in ["movups","movaps","movupd","movapd","movdqa","movdqu"] do
        rows := rows.push s!"{v}{op} {d},{srcReg}" |>.push s!"{v}{op} {d},{m}"
        rows := rows.push s!"{v}{op} {m},{d}"
      for src in [srcReg,m] do
        for op in ["addps","subps","mulps","divps","minps","maxps","haddps","andps",
            "orps","xorps","andpd","orpd","xorpd","pxor"] do
          rows := rows.push s!"{v}{op} {args},{src}"
        rows := rows.push s!"{v}shufps {args},{src},27" |>.push s!"{v}cmpps {args},{src},6"
        if !v.isEmpty then
          rows := rows.push s!"vpermilps {d},{src},177" |>.push s!"vpermilps {args},{src}"
          rows := rows.push s!"vblendvps {args},{src},{r}3"
      if !v.isEmpty then
        rows := rows.push s!"vbroadcastss {d},xmm2" |>.push s!"vbroadcastss {d},dword ptr [rsi]"
  return rows

private def operand : Operand → String
  | .reg _ w high => if high then "high8" else s!"r{w}"
  | .vec _ w => s!"v{w}"
  | .mem _ w => s!"m{w}"
  | .imm _ w => s!"i{w}"
  | .rel _ w => s!"rel{w}"

private def form (bs : Octets) : Option String := do
  if bs == Structural.DSO.fsAdd then return "add r64,fs:0"
  if let some i := decode bs then
    guard (Oath.X64.encode i == bs)
    let name := (reprStr i.operation.name).dropPrefix "Oath.X64.Mnemonic."
    let tag := if i.fields.head.vex then "VEX " else ""
    return s!"{tag}{name} {String.intercalate "," (i.operation.operands.map operand)}"
  let (f,[]) ← Fields.codec.read bs | none
  guard (Fields.codec.write f == bs)
  if let some op := LLVM.Calls.extra f then
    return match op with
      | .unary t k => s!"unary {t.width} {k}"
      | .duplicate _ w _ => s!"duplicate {w}"
      | .insert .. => "insert"
      | .odd .. => "odd"
      | .shuffle .. => "shuffle"
      | .extreme _ w _ _ hi => s!"extreme {w} {hi}"
      | .arithmetic k _ w _ _ => s!"arithmetic {k} {w}"
  guard (Machine.readSD bs).isSome
  let tag := if f.head.vex then "VEX " else ""
  let op := if f.head.op == 0x5d then "minsd" else "maxsd"
  return s!"{tag}{op} {operand (f.vrm 64)}"

private structure Case where
  asm : String
  code : Bytes
  forms : List String

private def assemble (dir : System.FilePath) (tool : String) (rows : Array String) :
    IO (Array Case) := do
  let src := dir / "forms.s"
  let obj := (dir / "forms.o").toString
  let bin := dir / "forms.bin"
  let blocks := rows.zipIdx.map fun (text,i) => s!"test{i}:\n  {text}\n"
  IO.FS.writeFile src (".intel_syntax noprefix\n.text\n" ++ String.join blocks.toList)
  let args := if tool == "as" then #["--64"] else
    #["-c","-integrated-as","-target","x86_64-linux-gnu","-march=x86-64-v3"]
  discard <| IO.Process.run {cmd := tool,args := args.push "-o" |>.push obj |>.push src.toString}
  let reloc ← IO.Process.run {cmd := "objdump",args := #["-r",obj]}
  require s!"{tool}: self-contained code" (!reloc.contains "RELOCATION RECORDS")
  discard <| IO.Process.run {cmd := "objcopy",args := #["-O","binary","-j",".text",obj,bin.toString]}
  let data := (← IO.FS.readBinFile bin).data
  let dump ← IO.Process.run {cmd := "objdump",args := #["-dwz","-Mintel",obj]}
  let mut cases : Array Case := #[]
  let mut pos := 0
  for line in dump.splitOn "\n" do
    if line.endsWith ">:" then
      let some text := rows[cases.size]? | throw (IO.userError s!"unexpected label: {line}")
      require s!"{tool}: label {line}" (line.endsWith s!" <test{cases.size}>:")
      cases := cases.push ⟨text,#[],[]⟩
    else if let _::bytes::op::_ := line.splitOn "\t" then
      let some cur := cases.back? | throw (IO.userError "missing assembler label")
      let raw ← unhex (bytes.replace " " "")
      let some name := form raw.data.toList | throw (IO.userError s!"{tool}: {cur.asm}: {line}")
      require s!"{tool}: {op}" (!op.contains "(bad)" && !op.contains ".byte" &&
        raw.data == data.extract pos (pos+raw.size))
      pos := pos + raw.size
      cases := cases.pop.push ⟨cur.asm,cur.code ++ raw.data,name::cur.forms⟩
  require s!"{tool}: complete listing" (cases.size == rows.size && pos == data.size &&
    cases.all fun c => !c.code.isEmpty)
  return cases

-- Word offsets in the observation: PC, data address, initial SP, eight
-- GPRs, flags, MXCSR, four full YMMs, 32 bytes of data, signal, FS, R10.
private def registers : List GP := [.rax,.rbx,.rcx,.rdx,.r8,.r9,.rbp,.rsp]
private def initial : List Nat := [0xfedcba9800000015,11,3,0,0xdeadbeef,0x804,0x1234]
private def lanes : List Nat := [
  0x4080000041000000,0xc100000040400000,0x408000003f800000,0x40000000c0000000,
  0x4000000040800000,0x3f80000041000000,0x4040000040800000,0xc000000041800000,
  0x3fc0000040000000,0x40800000c0000000,0x4100000040000000,0x3f80000040400000,
  0x0000000180000000,0x8000000000000002,0x0000000380000000,0x8000000000000004]
private def memory : List Nat :=
  [0x4000000040000005,0x3f80000040800000,0x4080000041000000,0xc000000040400000]

-- Only the two assemblers' encodings of the fixed catalogue reach the
-- CPU. Link them in .text. Never turn an input ELF or a sidecar into a
-- callable test. Isolate the three expected faults in child processes.
private def driver := r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>
#include <sys/resource.h>
typedef uint64_t word;
extern const word cases[][2], seed[36];
extern void execute(word *, word *, word);
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    struct rlimit no_core = {0,0};
    if (setrlimit(RLIMIT_CORE, &no_core)) return 6;
    FILE *out = fopen(argv[1], "wb");
    if (!out) return 2;
    for (unsigned i = 0; cases[i][0]; ++i) {
        word row[36], data[4] __attribute__((aligned(32)));
        memcpy(row, seed, sizeof row);
        memcpy(data, row+29, sizeof data);
        if (cases[i][1]) {
            /* The child traps before it can return a register snapshot. */
            row[0] = cases[i][0];
            row[1] = (word)data;
            row[2] = (word)&row;
            pid_t child = fork();
            if (child < 0) return 3;
            if (!child) { execute(row, data, cases[i][0]); _exit(0); }
            int status;
            if (waitpid(child, &status, 0) != child || !WIFSIGNALED(status)) return 4;
            row[33] = WTERMSIG(status);
        } else {
            execute(row, data, cases[i][0]);
            memcpy(row+29, data, sizeof data);
        }
        if (fwrite(row, sizeof row, 1, out) != 1) return 5;
    }
    return fclose(out) != 0;
}
"#

private def wrapper := r#"
.intel_syntax noprefix
.text
.global execute
execute:
  push rbx
  push rbp
  mov [rdi],rdx
  mov [rdi+8],rsi
  mov [rdi+16],rsp
  mov r11,rdx
  mov r10,fs:[0]
  mov [rdi+272],r10
  mov r10,[rdi+280]
  mov rax,[rdi+24]
  mov rbx,[rdi+32]
  mov rcx,[rdi+40]
  mov rdx,[rdi+48]
  mov r8,[rdi+56]
  mov r9,[rdi+64]
  mov rbp,[rdi+72]
  ldmxcsr [rdi+96]
  vmovdqu ymm0,[rdi+104]
  vmovdqu ymm1,[rdi+136]
  vmovdqu ymm2,[rdi+168]
  vmovdqu ymm3,[rdi+200]
  cmp eax,eax
  stc
  jmp r11
finish:
  mov [rdi+280],r10
  mov [rdi+24],rax
  mov [rdi+32],rbx
  mov [rdi+40],rcx
  mov [rdi+48],rdx
  mov [rdi+56],r8
  mov [rdi+64],r9
  mov [rdi+72],rbp
  mov [rdi+80],rsp
  pushfq
  pop qword ptr [rdi+88]
  stmxcsr [rdi+96]
  vmovdqu [rdi+104],ymm0
  vmovdqu [rdi+136],ymm1
  vmovdqu [rdi+168],ymm2
  vmovdqu [rdi+200],ymm3
  vzeroupper
  pop rbp
  pop rbx
  ret
"#

private def fault (c : Case) := ["ud2","int3","div rdx"].contains c.asm

private def seed : List Nat := List.flatten [[0,0,0],initial,[0,0,0x1f80],lanes,memory,[0,0,29]]

private def hardware (dir : System.FilePath) (cases : Array Case) : IO Bytes := do
  let c := dir / "driver.c"
  let s := dir / "driver.s"
  let app := (dir / "driver").toString
  let file := dir / "observations"
  require "observation size" (seed.length == 36)
  -- The word immediately before each probe is a read-only RIP-relative
  -- target for the indirect call/jump cases. No assembler relocations
  -- are permitted in the captured instruction bytes.
  let code := cases.zipIdx.map fun (t,i) =>
    s!".quad probe{i}+8\nprobe{i}:\n.byte {String.intercalate "," (t.code.toList.map toString)}\n  jmp finish\n"
  let table := cases.zipIdx.map fun (t,i) => s!".quad probe{i},{(fault t).toNat}\n"
  IO.FS.writeFile c driver
  IO.FS.writeFile s (String.join [wrapper,String.join code.toList,
    ".section .rodata\n.balign 8\n.global seed,cases\nseed:\n.quad ",
    String.intercalate "," (seed.map toString),"\ncases:\n",String.join table.toList,
    ".quad 0,0\n.section .note.GNU-stack,\"\",@progbits\n"])
  discard <| IO.Process.run {cmd := "cc",args := #["-O2","-no-pie","-Wall","-Wextra","-Werror",
    c.toString,s.toString,"-o",app]}
  discard <| IO.Process.run {cmd := app,args := #[file.toString]}
  let data := (← IO.FS.readBinFile file).data
  require "one hardware observation per encoding" (data.size == cases.size*36*8)
  return data

private def pack (xs : List Nat) := xs.foldr (fun x n => x + 2^64*n) 0

private def start (code : Bytes) (pc addr sp fs : Nat) : Machine := Id.run do
  let mem := ByteMap.empty.install pc code true false true
  let mem := mem.install (pc-8) (Codec.emit (pc+8) 8).toArray true false false
  let mem := mem.install fs (Codec.emit fs 8).toArray true false false
  let mem := mem.install addr (Codec.emit (pack memory) 32).toArray true true false
  let mem := mem.install (sp-32) (Array.replicate 32 0) true true false
  let flags : Flags := ⟨some true,some true,some false,some true,some false,some false⟩
  let mut core : State := {pc,mem,flags}
  for (r,n) in registers.zip initial do core := core.put r n
  let mut m : Machine := {core := ((core.put .rsi addr).put .rsp sp).put .r10 29}
  for i in [:4] do m := m.put ⟨i%16,Nat.mod_lt _ (by decide)⟩ true 256 (pack ((lanes.drop (4*i)).take 4))
  return m

private def result (m : Machine) (pc stop : Nat) (trace : List Nat) : Nat → Option (Machine × List Nat)
  | 0 => none
  | n+1 => if m.core.pc == stop then some (m,trace) else do
    guard (pc ≤ m.core.pc && m.core.pc < stop)
    let plan ← (LLVM.Calls.issueCPU m).toOption
    result plan.usual pc stop ((m.core.pc-pc)::trace) n

private def compare (test : Case) (data : Bytes) (i : Nat) : IO (List Nat) := do
  let get := fun (n : Nat) => (data.u64 ((i*36+n)*8)).getD 0
  let tls := test.code.toList == Structural.DSO.fsAdd
  let pc := if tls then Structural.DSO.tlsPC+7 else get 0
  let first := start test.code pc (get 1) (get 2) (get 34)
  let tag := s!"{test.asm} ({test.code.size} bytes)"
  if fault test then
    let signal := match first.issue with
      | .error .ud => 4
      | .error .breakpoint => 5
      | .error .divide => 8
      | _ => 0
    require s!"{tag}: fault" (signal != 0 && get 33 == signal)
    return [0]
  let run := if tls then (Structural.DSO.threadStep (get 34) first).map (·,[0])
    else result first pc (pc + test.code.size) [] (test.forms.length+1)
  let some (last,trace) := run
    | throw (IO.userError s!"{tag}: model did not reach the exit")
  require s!"{tag}: PC and R10" (last.core.pc == pc + test.code.size &&
    last.core.regs.read .r10 == some (get 35))
  for (reg,j) in registers.zipIdx do
    let got := last.core.regs.read reg
    require s!"{tag}: register {reg.val} model {got}, CPU {get (j+3)}" (got == some (get (j+3)))
  let f := last.core.flags
  for (bit,val) in [(0,f.cf),(2,f.pf),(4,f.af),(6,f.zf),(7,f.sf),(11,f.ofl)] do
    require s!"{tag}: flag {bit} model {val}, CPU {get 11}" (val.all (· == (get 11).testBit bit))
  require s!"{tag}: MXCSR model {last.mxcsr}, CPU {get 12}" (last.mxcsr == get 12)
  for j in [:4] do
    let r : GP := ⟨j%16,Nat.mod_lt _ (by decide)⟩
    let got := (last.vec r).bits
    let want := pack ((List.range 4).map fun k => get (13+4*j+k))
    require s!"{tag}: YMM{j} model {got}, CPU {want}" (got == want)
    require s!"{tag}: data word {j}" (last.core.mem.load (get 1 + j*8) 8 == some (get (29+j)))
  return trace

-- Plant independent changes in the first NOP observation. All four
-- channels are defined for that instruction.
private def controls (test : Case) (data : Bytes) : IO Unit := do
  require "first hardware control" (test.asm == "nop")
  for field in [3,11,13,29] do
    let offset := field * 8
    let some b := data[offset]? | throw (IO.userError "incomplete observation")
    let refused ← try
        discard <| compare test (data.setIfInBounds offset (b ^^^ 1)) 0
        pure false
      catch _ => pure true
    require s!"planted change to observation word {field}" refused

def tests : IO Unit := IO.FS.withTempDir fun dir => do
  let rows : Array String := integers ++ vectors
  let gnu ← assemble dir "as" rows
  let llvm ← assemble dir "clang-21" rows
  let mut union := gnu
  for a in gnu, b in llvm do
    require "matching form selections" (a.asm == b.asm)
    if a.code != b.code then union := union.push b
  let data ← hardware dir union
  let probes ← union.zipIdx.mapM fun (test,i) => do
    return (test.asm,test.code,← compare test data i)
  let some first := union[0]? | throw (IO.userError "empty probe union")
  controls first data
  Coverage.audit dir probes form seed
  IO.println s!"Compared {union.size} x86-64 cases ({rows.size} sources, GNU as and clang-21) against hardware"

end Checks.Acceptance.Forms
