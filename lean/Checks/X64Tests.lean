import Checks.Support
import Checks.X64Elf
import Checks.X64Decode

/- The fixed streams run without an assembler or a compiler. Set
   OATH_X64_TOOLS=1 with as, clang, llvm-mc, objcopy, objdump and
   llvm-objdump on PATH to regenerate and check both directions. -/
namespace Checks.X64Tests
open Oath.X64

private def forms : List String :=
  let scalar := ["movss","movsd","addss","addsd","subss","subsd","mulss","mulsd",
    "divss","divsd","cvtss2sd","cvtsd2ss","xorps","xorpd","andps","andpd"]
  let compare := ["ucomiss xmm1,xmm3","ucomisd xmm1,xmm3","cvttss2si r11,xmm3","cvttsd2si r11,xmm3"]
  let convert := ["cvtsi2ss","cvtsi2sd"]
  let packed := ["vaddps","vsubps","vmulps","vdivps","vmaxps","vminps","vandps",
    "vorps","vxorps","vhaddps","vpermilps"]
  ["vaddps ymm1,ymm2,ymm3","or qword ptr [r12+4*r9-8],5",
   "push r12","mov r12,r13","sub r12,8","add r12,8","bt r10,r11","shl r8,3","shr r9,5",
   "inc r9d","dec r11b","movzx r11d,r13b","imul r8,r9","cmovne r12,r13","setb r11b",
   "popcnt r10,r11","shrx r10,r11,r12","andn r10,r11,r12","rorx r10,r11,9","pop r12"] ++
  scalar.map (· ++ " xmm1,xmm3") ++ scalar.map ("v" ++ · ++ " xmm1,xmm2,xmm3") ++
  compare ++ compare.map ("v" ++ ·) ++ convert.map (· ++ " xmm1,r11") ++
  convert.map ("v" ++ · ++ " xmm1,xmm2,r11") ++ packed.map (· ++ " ymm1,ymm2,ymm3") ++
  ["vmovups ymm1,ymm3","vmovaps xmm8,xmm3","vcmpps ymm1,ymm2,ymm3,4",
   "vblendvps ymm8,ymm12,ymm3,ymm2","vshufps ymm1,ymm2,ymm3,5","vpermilps xmm10,xmm8,13",
   "vextractf128 xmm3,ymm1,1","vbroadcastss ymm1,xmm3","vsubps ymm8,ymm9,ymm10",
   "vzeroupper","leave","ret","ud2"]

-- Only the operands in the register and frame corpus need a printer.
-- Reassembly observes decoded names, operand order and register numbers,
-- independently of the lossless field writer.
deriving instance Repr for Mnemonic

private def renderArg : Operand → Option String
  | .reg n w false => do
    guard (n ≥ 8)
    return s!"r{n}" ++ (if w == 8 then "b" else if w == 32 then "d" else "")
  | .vec n w => some ((if w == 128 then "xmm" else "ymm") ++ toString n)
  | .imm n _ => some (toString n)
  | .mem ⟨false,some b,some x,s,d⟩ 64 => some s!"qword ptr [r{b}+{s}*r{x}{d}]"
  | _ => none

private def render (l : Line) : Option String := do
  let h := l.inst.fields.head
  let name := l.inst.operation.name
  let op := match name with
    | .cmov 5 => "cmovne"
    | .setcc 2 => "setb"
    | _ => ((reprStr name).dropPrefix "Oath.X64.Mnemonic.").toString
  let v := if h.vex && !(h.table ≥ 2 && h.op ≥ 0xf0) then "v" else ""
  let args ← l.inst.operation.operands.mapM renderArg
  return v ++ op ++ (if args.isEmpty then "" else " " ++ String.intercalate "," args)

private def hex (s : String) : Option Nat := do
  guard (!s.isEmpty)
  s.toList.foldlM (fun n c => do
    if c.isDigit then return 16*n + (c.toNat-'0'.toNat)
    guard ('a' ≤ c && c ≤ 'f')
    return 16*n + 10 + (c.toNat-'a'.toNat)) 0

private def octets : List Char → Option Octets
  | [] => some []
  | [_] => none
  | a::b::cs => do return (← hex (String.ofList [a,b])).toUInt8 :: (← octets cs)

-- GNU as, .intel_syntax noprefix, the forms above in order.
private def recorded :=
  "c5ec58cb4b834c8cf80541544d89ec4983ec084983c4084d0fa3da49c1e00349c1e90541ffc141fecb450fb6dd" ++
  "4d0fafc14d0f45e5410f92c3f34d0fb8d3c4429bf7d3c442a0f2d4c443fbf0d309415cf30f10cbf20f10cbf30f" ++
  "58cbf20f58cbf30f5ccbf20f5ccbf30f59cbf20f59cbf30f5ecbf20f5ecbf30f5acbf20f5acb0f57cb660f57cb" ++
  "0f54cb660f54cbc5ea10cbc5eb10cbc5ea58cbc5eb58cbc5ea5ccbc5eb5ccbc5ea59cbc5eb59cbc5ea5ecbc5eb" ++
  "5ecbc5ea5acbc5eb5acbc5e857cbc5e957cbc5e854cbc5e954cb0f2ecb660f2ecbf34c0f2cdbf24c0f2cdbc5f8" ++
  "2ecbc5f92ecbc461fa2cdbc461fb2cdbf3490f2acbf2490f2acbc4c1ea2acbc4c1eb2acbc5ec58cbc5ec5ccbc5" ++
  "ec59cbc5ec5ecbc5ec5fcbc5ec5dcbc5ec54cbc5ec56cbc5ec57cbc5ef7ccbc4e26d0ccbc5fc10cbc57828c3c5" ++
  "ecc2cb04c4631d4ac320c5ecc6cb05c4437904d00dc4e37d19cb01c4e27d18cbc441345cc2c5f877c9c30f0b"

-- The complete 267-byte entry of the Blood library measured in X64Elf.
private def twice :=
  "554889e54157415641554154534881ec28010000897dcc488d3ddaed0000e8cddb00004889c34c8da888040000" ++
  "4c8bb0880400004c8975b84989c78b80c8050000488945c0488d8b3004000048894dd083bb3004000000756b" ++
  "4c8da5b0feffff4c89e7ff154fee00004d89650085c0742b498d87b0040000488b4db849894d00488b4dc08b" ++
  "901c01000048c1e2204809ca4889901801000031c0eb168b4dcc01c972404d897500488b45d0833800753f89c8" ++
  "4881c4280100005b415c415d415e415f5dc380bb3404000000758c488b45d0c70000000000c6833000000000e9" ++
  "76ffffff488d3d7eaaffffe861c9ffff80bb340400000075b8488b45d0c70000000000c6833000000000eba5"

private def stream (label : String) (pc : Nat) (bs : Octets) : IO (List Line) := do
  let some ls := decodeStream pc bs | throw (IO.userError s!"{label}: stream refused")
  require s!"{label}: exact bytes" (decide (ls.flatMap (fun l => Oath.X64.encode l.inst) = bs))
  return ls

private def corpus (label : String) (bs : Octets) : IO (List Line) := do
  let ls ← stream label 0 bs
  require s!"{label}: instruction count" (ls.length == forms.length)
  for (l,form) in ls.zip forms do
    let some text := render l | throw (IO.userError s!"{label}: cannot render {form}")
    require s!"{label}: {form}, got {text}" (text == form)
  return ls

private def run (cmd : String) (args : Array String) : IO String := do
  let r ← IO.Process.output {cmd,args}
  unless r.exitCode == 0 do throw (IO.userError s!"{cmd}: {r.stderr}")
  return r.stdout

private def assemble (dir : System.FilePath) (tool source : String) : IO Octets := do
  let src := dir / "input.s"
  let obj := (dir / "code.o").toString
  let bin := dir / "code.bin"
  IO.FS.writeFile src (".intel_syntax noprefix\n.text\n" ++ source ++ "\n")
  let args := if tool == "as" then #["--64"]
              else if tool == "clang" then #["-c","-target","x86_64-linux-gnu","-march=x86-64-v3"]
              else #["-triple=x86_64-linux-gnu","-filetype=obj","-x86-asm-syntax=intel"]
  discard <| run tool (args ++ #["-o",obj,src.toString])
  discard <| run "objcopy" #["-O","binary","-j",".text",obj,bin.toString]
  return (← IO.FS.readBinFile bin).data.toList

private def listing (tool file : String) (ls : List Line) (extra : Array String := #[]) :
    IO (List String) := do
  let text ← run tool (#["-d","-Mintel","--no-show-raw-insn","-z"] ++ extra ++ #[file])
  let rows := (text.splitOn "\n").filterMap fun line => do
    let addr::body::_ := line.splitOn ":" | none
    let pc ← hex addr.trimAscii.toString
    return (pc,(body.takeWhile (· != '#')).trimAscii.toString)
  require s!"{tool}: instruction starts" (rows.map Prod.fst == ls.map Line.pc)
  return rows.map Prod.snd

private def tools : IO Unit := IO.FS.withTempDir fun dir => do
  let obj := (dir / "code.o").toString
  for tool in ["as","clang","llvm-mc"] do
    let bs ← assemble dir tool (String.intercalate "\n" forms)
    let ls ← corpus tool bs
    let some text := ls.mapM render | throw (IO.userError "missing instruction spelling")
    let rebuilt ← assemble dir tool (String.intercalate "\n" text)
    require s!"{tool}: assemble decoded operands" (decide (rebuilt = bs))
    for dis in ["objdump","llvm-objdump"] do
      let out ← listing dis obj ls
      let again ← assemble dir tool (String.intercalate "\n" out)
      require s!"{tool}/{dis}: disassemble and reassemble" (decide (again = bs))
    -- Assemblers split a long pad differently. Always walk the actual
    -- section and compare offsets, including those after the return.
    let code ← assemble dir tool
      "call .Lcold\njne .Lcold\njmp .Lexit\n.nops 37\n.Lexit: ret\n.Lcold: ud2"
    let pad ← stream tool 0 code
    for dis in ["objdump","llvm-objdump"] do discard <| listing dis obj pad
    IO.println s!"Checked {tool}: {ls.length} round trips and {pad.length} branch/padding instructions"

def tests : IO Unit := do
  let some bs := octets recorded.toList | throw (IO.userError "bad assembly fixture")
  discard <| corpus "x86-64" bs
  let some body := octets twice.toList | throw (IO.userError "bad entry fixture")
  let ls ← stream "twice" 0x7080 body
  require "twice: full entry" (body.length == 267 && ls.length == 68)
  require "ELF and instruction readers agree"
    ((decodeEntry X64Elf.fixture (ascii "twice")).any (fun p => p.2.length == 6))
  let external := (← IO.getEnv "OATH_X64_TOOLS") == some "1"
  if external then tools
  for (env,name,count) in [("TWICE","twice",68),("SEARCH","binary_search",137),
      ("PRIME","prime_count_efficient",145)] do
    if let some path ← IO.getEnv s!"OATH_X64_{env}" then
      let file ← IO.FS.readBinFile path
      let some (e,lines) := decodeEntry file.data (ascii name)
        | throw (IO.userError s!"{name}: ELF or instruction stream refused")
      require s!"{name}: measured stream" (lines.length == count &&
        decide (lines.flatMap (fun l => Oath.X64.encode l.inst) = e.body.toList))
      if name == "twice" then require "twice: recorded bytes" (decide (body = e.body.toList))
      if external then
        for dis in ["objdump","llvm-objdump"] do
          discard <| listing dis path lines #[s!"--start-address={e.entry.value}",
            s!"--stop-address={e.entry.value+e.entry.size}"]
      IO.println s!"Checked Blood {name}: {count} instructions, {e.body.size} bytes"
  IO.println s!"Checked {forms.length} x86-64 forms and the complete Blood twice entry"

end Checks.X64Tests
