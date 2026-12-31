import Checks.X64FallbackExec
import Checks.X64SharedExec

/- Walk selected executable extents independently with GNU objdump and the
   LLVM 21 disassembler used by clang-21. Keep both tools' form inventories:
   equivalent instructions need not have identical mnemonic spellings.
   Never use a validator hint or the decoder under test to choose boundaries. -/
namespace Checks.Acceptance.Coverage
open Oath.X64

private structure Span where
  subject : String
  hash : String
  offset : Nat
  code : Bytes
  visited : List Nat := []

private def digest (file : Bytes) := Oath.BIR.Pin.hex (Oath.sha256 ⟨file⟩)

private def extent (label hash : String) (file : Bytes) (l : Layout) (pc size : Nat) :
    IO Span := do
  let some offset := l.fileOffset pc size | throw (IO.userError s!"{label}: unmapped extent")
  let some code := file.slice offset size | throw (IO.userError s!"{label}: truncated extent")
  require s!"{label}: nonempty text" (size > 0 && (l.named ".text").any (·.covers pc size))
  return {subject := label,hash,offset,code}

private def optimized (pkg : String) (file : Bytes) (entries : List String) : IO (List Span) := do
  let hash := digest file
  let some l := Layout.read file 0 | throw (IO.userError pkg)
  let some symbols := (do
    let str ← l.named ".dynstr"
    let ds ← l.dynamic file str (← l.named ".dynamic")
    l.symbols file ds (← l.named ".text") str) | throw (IO.userError s!"{pkg}: symbols")
  let spans ← ("blood_last_trap_code" :: entries.eraseDups).mapM fun name => do
    let some sym := selectExport symbols (ascii name) | throw (IO.userError name)
    extent s!"LLVM/{pkg}/{name}" hash file l sym.value sym.size
  if pkg != "x64calls" then return spans
  -- The pinned calls image is stripped. This interval contains the four
  -- private callees bits, divide, down and small, including their cold
  -- blocks and padding. Loader and host services retain their contracts.
  return (← extent "LLVM/x64calls/local" hash file l 0x7400 0xa0) :: spans

private def structural (name : String) : IO (List Span) := do
  let bir ← faultBytes name
  let some file := Structural.DSO.emit bir | throw (IO.userError s!"{name}: structural emission")
  let some l := Layout.read file 0 | throw (IO.userError name)
  let some text := l.named ".text" | throw (IO.userError name)
  -- The final RX section, including the entry, getter, services and
  -- INT3 padding, is contiguous. Keep its file offsets, not link PCs.
  return [← extent s!"structural/{name}" (digest file) file l text.addr text.size]

private def cohort : IO (List Span) := do
  let mut spans : List Span := []
  for (dir,names) in [
      ("x64llvm",X64LLVMExec.cases.map (·.name)),
      ("x64loops",X64LoopsExec.cases.map (·.name)),
      ("x64calls",X64CallsExec.cases.map (·.name))] do
    let file ← X64FallbackExec.saved ⟨dir,"",.llvm,[]⟩
    spans := spans ++ (← optimized dir file names)
  for (stem,hash,names) in [
      ("frames/release","34a89c5bb5065868a3f0d6e39e3df38889270605eb3c5f6c7f1e5f699d2b895b",
        X64LoopsExec.frames.map fun f => s!"frame{f.1}"),
      ("cmov","d1c47ebd420dc9027776a408868b4dd72ddee8bf9abb72b4ab575fa55b976e50",["search"]),
      ("elided","fd3794bcab26c128978362bc1a7262d8fb293f8ac63b3fce41e0e34a06453a13",["search"])] do
    spans := spans ++ (← optimized stem (← X64LoopsExec.pinned stem hash) names)
  let fixtures := "x64calls/scale_probe" :: "x64llvm/neutral" :: X64SharedExec.fixtures.map Prod.fst
  for name in fixtures do spans := spans ++ (← structural name)
  return spans

-- Use LLVM's stable C interface so this lane needs no separate llvm-mc
-- or llvm-objdump executable. Unknown instructions are fatal.
private def llvm := r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
extern void LLVMInitializeX86TargetInfo(void), LLVMInitializeX86Target(void),
            LLVMInitializeX86TargetMC(void), LLVMInitializeX86Disassembler(void);
extern void *LLVMCreateDisasm(const char *, void *, int, void *, void *);
extern int LLVMSetDisasmOptions(void *, uint64_t);
extern size_t LLVMDisasmInstruction(void *, uint8_t *, uint64_t, uint64_t, char *, size_t);
extern void LLVMDisasmDispose(void *);
int main(int argc, char **argv) {
    if (argc != 3) return 1;
    FILE *f = fopen(argv[1], "rb");
    size_t size = strtoul(argv[2], NULL, 10);
    uint8_t *bs = malloc(size);
    if (!f || !bs || fread(bs,1,size,f) != size || fgetc(f) != EOF || fclose(f)) return 2;
    LLVMInitializeX86TargetInfo();
    LLVMInitializeX86Target();
    LLVMInitializeX86TargetMC();
    LLVMInitializeX86Disassembler();
    void *ctx = LLVMCreateDisasm("x86_64-linux-gnu", NULL, 0, NULL, NULL);
    if (!ctx || !LLVMSetDisasmOptions(ctx,4)) return 3;
    for (size_t i = 0; i < size;) {
        char text[512];
        size_t n = LLVMDisasmInstruction(ctx, bs+i, size-i, i, text, sizeof text);
        if (!n || n > size-i) { fprintf(stderr,"LLVM refused offset %zu\n",i); return 4; }
        printf("%zu:%s\n", n, text);
        i += n;
    }
    LLVMDisasmDispose(ctx);
    free(bs);
    return 0;
}
"#

private def listing (dir : System.FilePath) (code : Bytes) : IO (Array String × Array String) := do
  let file := dir / "text.bin"
  let src := dir / "listing.c"
  let app := (dir / "llvm-listing").toString
  IO.FS.writeBinFile file ⟨code⟩
  IO.FS.writeFile src llvm
  discard <| IO.Process.run {cmd := "clang-21",args := #["-O2","-Wall","-Wextra","-Werror",
    src.toString,"-l:libLLVM.so.21.1","-o",app]}
  let a ← IO.Process.run {cmd := "objdump",args := #["-Dwz","-b","binary","-m","i386:x86-64",
    "-Mintel",file.toString]}
  let b ← IO.Process.run {cmd := app,args := #[file.toString,toString code.size]}
  return (((a.splitOn "\n").filter (·.contains ":\t")).toArray,
    ((b.splitOn "\n").filter (· != "")).toArray)

private def arg (s : String) : String := Id.run do
  let a := s.trimAscii.toString
  if a.contains '[' || a.contains "fs:" then
    let width := (a.splitOn " ptr ").headD ""
    let size := if width.contains '[' then "address" else width
    let mode := if a.contains "fs:" then "fs" else if a.contains "rip" then "rip"
      else if a.contains '*' then "indexed" else "base"
    return s!"{size}/{mode}"
  if a.startsWith "xmm" then return "xmm"
  if a.startsWith "ymm" then return "ymm"
  if a.startsWith "r" then
    for suffix in ["b","w","d"] do
      if a.endsWith suffix && (a.drop 1).toString.toList.head?.any Char.isDigit then return s!"r{suffix}"
    return "r64"
  if a.startsWith "e" then return "rd"
  if ["ah","bh","ch","dh"].contains a then return "high"
  if ["al","bl","cl","dl","sil","dil","bpl","spl"].contains a then return "rb"
  if ["ax","bx","cx","dx","si","di","bp","sp"].contains a then return "rw"
  return "literal"

-- Use each tool's own operand spelling, independently of the Lean
-- decoder. Retain the decoder's encoded widths as a third check.
private def key (text : String) : String :=
  let words := ((text.takeWhile (· != '#')).toString.toLower.splitToList Char.isWhitespace).filter (· != "")
  let words := words.dropWhile (["data16","cs","rex.w"].contains ·)
  let name := words.headD ""
  let args := (String.intercalate " " words.tail).splitOn ","
  if name == "nop" || words.tail.isEmpty then name else s!"{name} {String.intercalate "," (args.map arg)}"

private def parse (gnu clang : String) : IO (Bytes × String × String) := do
  let [_,raw,text] := gnu.splitOn "\t" | throw (IO.userError gnu)
  let bytes := (← unhex (raw.replace " " "")).data
  let size := (clang.takeWhile (· != ':')).toString
  require s!"GNU/LLVM boundary: {gnu} / {clang}" (size.toNat? == some bytes.size &&
    !bytes.isEmpty && !text.contains "(bad)" && !text.contains ".byte")
  return (bytes,key text,key (clang.drop (size.length+1)).toString)

def audit (dir : System.FilePath) (probes : Array (String × Bytes × List Nat))
    (decodeForm : Octets → Option String) (seed : List Nat) : IO Unit := do
  let images ← cohort
  let samples := probes.map fun (name,code,trace) => Span.mk name "" 0 code trace
  let spans := samples ++ images.toArray
  let (gnu,clang) ← listing dir (spans.flatMap (·.code))
  require "GNU/LLVM listing sizes" (gnu.size == clang.size)
  let mut count := 0
  let mut tested : Std.HashMap String String := {}
  let mut required : Std.HashSet String := {}
  let mut missing : Std.HashSet String := {}
  let mut receipt : Array String := #[]
  for span in spans do
    let mut pos := 0
    while pos < span.code.size do
      let some a := gnu[count]? | throw (IO.userError s!"short GNU listing: {span.subject}")
      let some b := clang[count]? | throw (IO.userError s!"short LLVM listing: {span.subject}")
      let (raw,x,y) ← parse a b
      require s!"{span.subject}: byte range" (span.code.extract pos (pos+raw.size) == raw)
      let some op := decodeForm raw.toList | throw (IO.userError s!"{span.subject}: {a}")
      let ident := s!"{x}\t{y}\t{op.trimAscii}"
      if span.hash.isEmpty then
        -- A branch can jump over padding or another probe instruction.
        -- Only count instructions reached by a successful differential run.
        if span.visited.contains pos then
          tested := tested.insert ident s!"{span.subject}\t{pos}\t{Oath.BIR.Pin.hex ⟨raw⟩}"
      else
        if !tested.contains ident then missing := missing.insert ident
        if !required.contains ident then
          let probe := tested.getD ident ""
          receipt := receipt.push s!"{span.subject}\t{span.hash}\t{span.offset+pos}\t{Oath.BIR.Pin.hex ⟨raw⟩}\t{ident}\t{probe}"
        required := required.insert ident
      pos := pos + raw.size
      count := count + 1
  require "exact end of both disassemblies" (count == gnu.size)
  unless missing.isEmpty do
    throw (IO.userError s!"Missing hardware forms:\n{String.intercalate "\n" missing.toList}")
  if let some path ← IO.getEnv "OATH_X64_FORMS_REPORT" then
    let cpu := ((← IO.FS.readFile "/proc/cpuinfo").splitOn "\n").takeWhile (· != "")
    let info := cpu.filter fun s => s.startsWith "model name" || s.startsWith "flags"
    IO.FS.writeFile path (String.join [
      String.join (info.map fun line => s!"# {line}\n"),s!"# Seed words: {seed}\n",
      "# Hardware vs Lean: exact defined results and fault signals\n",
      "subject\tsha256\toffset\tencoding\tGNU\tLLVM\tLean\tprobe\tprobe offset\tprobe encoding\n",
      String.join (receipt.toList.map (· ++ "\n"))])
  IO.println s!"GNU/LLVM union: {images.length} executable ranges, {required.size} required forms, {tested.size} tested, 0 missing"

end Checks.Acceptance.Coverage
