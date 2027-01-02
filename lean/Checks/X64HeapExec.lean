import Checks.X64Heap
import Checks.Support
import Checks.Translator

/- Blood 0.0.28 Library links, one selected entry at a time, with
   AllowWithProof, Refuse and OmitImplicit. The structural emitter binds
   its own three imports, independently of Blood's native runtime. -/
namespace Checks.X64HeapExec
open Oath.X64 Oath.X64.Structural
open Checks.X64Heap
open Checks.X64Structural (base)

def fixtures : List (String × List (Nat × Outcome)) := [
  ("work",[(0,.normal 0),(1,.normal 1),(2,.normal 9),(3,.normal 9),(4,.normal 9)]),
  ("limits",[(0,.trap 3),(1,.normal 513),(2,.normal 513),(3,.normal 513),(4,.trap 3)]),
  ("write",[(0,.normal 123456789),(1,.normal 270544960),(2,.trap 3)]),
  ("text",[(0,.normal 5),(1,.normal 109),(4,.normal 114),(5,.normal 0)]),
  ("bytes",[(1,.normal 195),(2,.normal 169),(6,.trap 3)])]

-- A null allocation must take the explicit resource exit, even with
-- another live vector or a failed reallocation. Run the machine past
-- that failure separately from the generic refinement checker.
def exhaustedRun (ctx : Heap.Context) : Bool := Id.run do
  let mut x := Heap.clean ctx.host.start
  for _ in [:600] do
    if x.machine.core.pc == ctx.image.stop then
      return x.failed && x.blocks.isEmpty && SysV.returned ctx.host.start x.machine &&
        decide (x.machine.core.regs.read GP.rax = some 0 ∧ x.machine.core.regs.read GP.rdx = some 13) &&
        (ctx.image.tls.read x.machine.core.mem).any (·.code == 13)
    let some y := ctx.next x | return false
    x := y
  return false

def mutation (bir : List Nat) (p : Heap.Plan) (t : Text) (call : Bool) :=
  let expected := Fields.codec.write (Storage.access true 1 2 1 0)
  (t.lines.find? fun l => if call then decide (l.edge = .call imports.alloc)
      else decide (Oath.X64.encode l.inst = expected)).any fun l =>
    let offset := l.pc-base
    let bytes := if call then
        let disp := imports.realloc-(l.pc+5)
        t.listing.bytes.take offset ++ Fields.codec.write (Branch.field .call disp) ++
          t.listing.bytes.drop (offset+5)
      else t.listing.bytes.set (offset+3) 1
    (decodeStream base bytes).any fun lines =>
      let changed := {t with listing := {t.listing with bytes},lines}
      !Heap.matchesCode imports base p bytes p.pool.bytes &&
        (Heap.certify base bir (host p changed 2) 128 600).isNone

def tests : IO Unit := do
  require "x86-64 heap ownership, service effects, bounds and guard elimination"
    (growth && stale && exhausted && missing && collision && afterDrop && bounds &&
      emptyPop && removed && changed true && changed false)
  for (name,cases) in fixtures do
    let bir ← faultBytes s!"heap/{name}"
    let some p := Heap.read bir | throw (IO.userError s!"heap layout: {name}")
    let some t := Heap.emit imports base p | throw (IO.userError s!"heap stream: {name}")
    for (n,result) in cases do
      let r := Heap.certify base bir (host p t n) 128 600
      require s!"x86-64 heap: {name}({n})" (decide (r.map (·.answer) = some result))
    if name == "work" then
      require "x86-64 heap: inferred BufGet" (p.program.code.any fun (_,i) =>
        i.action matches .guard (.bufGet ..) .proved)
      require "x86-64 heap: mutated store or service call"
        (mutation bir p t false && mutation bir p t true)
      for kind in [Heap.Service.alloc,.realloc] do
        let h := host p t 2 (policy (some kind))
        require "x86-64 heap: resource refusal and cleanup"
          ((Heap.certify base bir h 128 600).isNone && (Heap.prepare base p t h).any exhaustedRun)
      for bad in [fun _ _ => none,fun _ _ => some base,fun _ _ => some old.ptr] do
        require "x86-64 heap: missing service, code or live allocation overlap"
          (Heap.certify base bir (host p t 2 bad) 128 600).isNone
    if name == "text" then
      require "x86-64 heap: inferred StrByte" (p.program.code.any fun (_,i) =>
        i.action matches .guard (.strByte ..) .proved)
      let h := host p t 1
      for (bytes,w) in [(p.pool.bytes,true),(p.pool.bytes.set 0 0,false)] do
        let mem := h.start.core.mem.install imports.pool bytes.toArray true w false
        let bad := {h with start := {h.start with core := {h.start.core with mem}}}
        require "x86-64 heap: writable or substituted pool" (Heap.certify base bir bad 128 600).isNone
  IO.println "Checked structural x86-64 Vec, UTF-8 bytes, cleanup and System V allocator services"

end Checks.X64HeapExec
