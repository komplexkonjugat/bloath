import Lean.Compiler.ImplementedByAttr
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.Path
import OathKernel.LoopsAdequacy

/- Run from lean/ with `lake env lean --run Checks/LoopsAdequacyGate.lean`.
   Only the umbrella brings application modules into this environment. -/
namespace Checks.LoopsAdequacyGate
open OathKernel OathKernel.Native OathKernel.LoopsAdequacy
open Oath.BIR Oath.BIR.Generic

section
open Lean

-- Traverse proofs as well as definitions, stopping at imported results.
private def reaches (env : Environment) (owned : Std.HashSet Name) (root target : Name) :
    Bool := Id.run do
  let mut seen : Std.HashSet Name := {root}
  let mut pending := #[root]
  for _ in [:owned.size] do
    let some n := pending.back? | break
    pending := pending.pop
    let some ci := env.find? n | return false
    for dep in ci.getUsedConstantsAsSet do
      if dep == target then return true
      if owned.contains dep && !seen.contains dep then
        pending := pending.push dep
        seen := seen.insert dep
  return false

run_cmd
  let env := (← getEnv).setExporting false
  let family := `OathKernel.LoopsAdequacy
  let excluded := [`Oath.Consistency, `Oath.Conversion, `Oath.Elimination, `Oath.Equal,
    `Oath.Graph, `Oath.Infer, `Oath.Module, `Oath.Preservation, `Oath.Primitives,
    `Oath.Reduction, `Oath.Relocation, `Oath.Rewrite, `Oath.Semantics, `Oath.Syntax,
    `Oath.Typing, `Oath.Universe, `Oath.Values, `Oath.Weak, `OathKernel.Dependent]
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then throwError "legacy dependency: {mod}"
  unless (env.getModuleIdx? family).isSome do throwError "missing loops adequacy umbrella"
  let mut files := 0
  for path in ← (System.FilePath.mk "OathKernel/LoopsAdequacy").walkDir do
    unless path.extension == some "lean" do continue
    let mod ← moduleNameOfFileName path none
    unless (env.getModuleIdx? mod).isSome do throwError "missing umbrella import: {mod}"
    files := files + 1
  let mut owned : Std.HashSet Name := {}
  let mut theorems := 0
  for (n, ci) in env.constants do
    let localModule := (env.getModuleIdxFor? n).any fun i =>
      family.isPrefixOf env.header.moduleNames[i.toNat]!
    unless localModule || family.isPrefixOf n do continue
    owned := owned.insert n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Compiler.getImplementedBy? env n).isSome then
      throwError "unexpected declaration or implementation override: {n}"
    if ci.isTheorem then theorems := theorems + 1
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do throwError "{n} depends on {ax}"
  let applications := [
    (``native_loop_contract, ``Loops.reconstruct_sound),
    (``native_loop_bounded, ``Loops.reconstruct_sound),
    (``native_recursive_contract, ``Recursion.reconstruct_sound),
    (``native_recursive_bounded, ``Recursion.reconstruct_sound),
    (``native_recursive_equiv, ``Recursion.Side.selected),
    (``native_recursive_reference, ``Recursion.Side.denies),
    (``native_immutable, ``Immutable.recover_sound),
    (``native_immutable_pair, ``Immutable.recover_sound),
    (``native_immutable_total, ``Immutable.recover_sound),
    (``native_immutable_counter, ``View.trace_steps)]
  for (root, operational) in applications do
    unless owned.contains root && (env.find? root).any (·.isTheorem) do
      throwError "missing adequacy result: {root}"
    for dep in [``native_okp1_consumer_sound, ``native_okc1_consumer_sound, operational] do
      unless reaches env owned root dep do throwError "{root} does not use {dep}"
  logInfo m!"LoopsAdequacy: {files} modules, {owned.size} constants ({theorems} theorems) \
    within \{propext, Quot.sound}, {applications.length} dual replay paths, no legacy imports"

end

private def require (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"loops adequacy: {what}")

private def okp1 (pin proof : Bytes) : Bytes :=
  let data := [79,75,80,49] ++ Cert.le 4 pin.length ++ pin ++ proof
  data ++ (Oath.sha256 ⟨data.toArray⟩).data.toList

private def refuse (label : String) (s : NativeStatement) (actual : Subject)
    (budget : Nat) (raw packed : Bytes) : IO Unit := do
  require s!"{label} OKP1 accepted" (replayNativeOKP1 s actual budget raw).isNone
  require s!"{label} OKC1 accepted" (replayNativeOKC1 s actual budget packed).isNone

-- Rebuild both envelopes, keeping the descriptor, pin digest, checksums
-- and work charge valid. A changed request is replayed even against a
-- matching changed pin, so the detached proof itself must fail.
private def mutate (label : String) (s : NativeStatement) (w : Expressiveness.Witness)
    (rows proof : List Row) : IO Unit := do
  let alt : NativeStatement :=
    ⟨s.expected,[⟨[],[⟨rows,(List.range (rows.length-1)).toArray,#[]⟩]⟩]⟩
  let some job := alt.job | throw (IO.userError s!"{label}: malformed request")
  let pin := job.consumerPin
  let payload := Job.singleProof proof
  let changes := ((w.pin ++ w.payload).zipWith (· != ·) (pin ++ payload)).count true
  require s!"{label}: expected a single changed byte"
    (changes == 1 && pin.length == w.pin.length && payload.length == w.payload.length)
  let k := w.ticks
  require s!"{label}: meter" ((GraphCheck.preflight k pin payload).map (·.ticks) == some k)
  require s!"{label}: graph accepted" (GraphCheck.checkGraph k pin payload).isNone
  let some pair := Codec.pack .D k (pin,payload) | throw (IO.userError s!"{label}: packing")
  let packed := Cert.wire ⟨Cert.descriptor s.expected [],Cert.digest pin,0,pair⟩
  let raw := okp1 pin payload
  require s!"{label}: OKP1 framing" (decodeNativeOKP1 raw k == some (pin,payload))
  let some c := Cert.decode_cert packed | throw (IO.userError s!"{label}: OKC1 framing")
  require s!"{label}: expansion" (Codec.expand .D k c.compact == some (pin,payload))
  refuse label alt s.expected k raw packed
  if pin != w.pin then refuse s!"{label} original pin" s s.expected k raw packed

private def replay {X : Type} (label : String) (f : Family) (j : Job X) : IO Unit := do
  let w := graph f
  let s := LoopsAdequacy.statement f j.expected
  let some job := s.job | throw (IO.userError s!"{label}: statement construction")
  let consumer := JobAdapter.describe j
  require s!"{label}: consumer binding" (job.expected == consumer.expected &&
    job.consumerPin == consumer.consumerPin && job.root == consumer.root && job.consumerPin == w.pin)
  let k := w.ticks
  let raw := okp1 w.pin w.payload
  let some packed := Cert.encode_cert job j.expected k w.payload []
    | throw (IO.userError s!"{label}: OKC1 encoding")
  let some e := replayNativeOKP1 s j.expected k raw | throw (IO.userError s!"{label}: OKP1")
  let some r := replayNativeOKC1 s j.expected k packed | throw (IO.userError s!"{label}: OKC1")
  require s!"{label}: exact charge and closed graph"
    (e.state.batch.ticks == k && e.residual.isEmpty && r.residual.isEmpty && r.mask == 0 &&
      e.last.frame.publicRows == j.root && e.last.proof == w.proofRows)
  refuse s!"{label} short budget" s j.expected (k-1) raw packed
  let wrong := {j.expected with observation := j.expected.observation ++ [0]}
  refuse s!"{label} wrong subject" s wrong k raw packed
  let request := w.rows.map fun row => if row.op == 17 then {row with b := 9} else row
  mutate s!"{label} request" s w request w.proofRows
  let rule := w.proofRows.map fun row => if row.op == 70 then {row with b := 1} else row
  mutate s!"{label} induction rule" s w w.rows rule
  IO.println s!"{label}: OKP1 and OKC1, {k} ticks, residual = []; refused short budget, \
    wrong subject, changed request and changed induction rule"

-- Complete x86_64-unknown-linux-gnu links from Blood 0.0.30. Keep the
-- gate standalone so it can also run in a Lean-only checkout.
private def image (name hex : String) : IO Image := do
  let s := hex.replace "\n" ""
  let bytes := s.toUTF8
  require s!"{name}: invalid BIR hex" (!s.isEmpty && bytes.size % 2 == 0 &&
    s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')))
  let digit := fun (c : UInt8) => if c ≤ 57 then c-48 else c-87
  let mut wire := ByteArray.empty
  for i in [:bytes.size:2] do
    wire := wire.push (16 * digit bytes[i]! + digit bytes[i+1]!)
  return ⟨("oath_input:example." ++ name).toUTF8.data.toList,wire.data.toList⟩

-- adonm/bloodgate 38ebc8b, cache_store.blood:37-45 (Apache-2.0).
-- Original: release-examples/ecosystem/varint_len/reference.blood.
-- The second link rewrites its loop as
--   if v < 128u64 { 1u64 } else { 1u64 + pb_varint_len(v >> 7u64) }
-- Each was linked as a standalone @oath entry with --emit-bir.
private def loopHex := r#"
4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b
6e6f776e2d6c696e75782d676e750100f1c5f8b7f082be49e0e0aae09bf58bfb09eff8add7ba9291cf58da938f81b296
bf8483010300020301000000000000000100018a05b20111000000000000000000000000000000000000000000000000
000000000000000000000400000000000000000600020108040000000000000001010100000000000000010201000209
0003000000000000000000000000000209000200000000000000010301000209000a0000000000000000000000000000
0000000000000000000000000000000000000000000000000000000209000000010d0200000001030000000000000000
0000000001066c6f63616c30000100010400066c6f63616c3001020100000001066c6f63616c3101000101000002066c
6f63616c32010001020000030574656d7033000100000011010101010201010100010101000000010006000262300400
010100000203010000000101230100000000010201000000010322010000000000010323020001000000010001026231
03000109000202038001000001020300020001082203020000000001070504011a030200000104030400010502026232
02000117000d0000000001162303000d0000000500030262330a00010f00050203070000010206000200010e22060200
000000010d050701210605000000010b23020007000000010b00080000000001140009020301000001020a0001000113
220a01000000000112050b01000a0900000001102301000b0000000110000c0000000001000402623400000200050262
350201010e0003000118250e03000001020f0001000118220f01000000030f01040000000000000000ff000001010400
000000110000000000000000000000000000000000000000000604000000000000000000010003000000000000000200
0002000000000001000a000000000000000000000000000000000000000000010000000100020000000001000f010000
0100206f6174685f696e7075743a6578616d706c652e70625f766172696e745f6c656e0000
"#

private def recursiveHex := r#"
4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7501000000000001187838365f36342d756e6b
6e6f776e2d6c696e75782d676e750100f1c5f8b7f082be49e0e0aae09bf58bfb09eff8add7ba9291cf58da938f81b296
bf848301030002030100000000000000010001c103b2010c000000000000000000000000000000000000000000000000
020000000005000201000300000000000000000000000000020100070000000000000000000000000000000000000000
000000000000000101010002010002000000000000000101010002010000000105010000000101000000000000000001
066c6f63616c30000100010200066c6f63616c30010201000000010574656d703101010000000c010102010101010101
010101050002623003000103000002038001000001020100000001022201000000000001010502011701000000010202
03000001026231070001060004020301000000010a000502030700000102060000000109220600000000000108050701
210605000000010745080001000700000000010505090100040800000001052301000900000004000202623202000104
000302030100000001042301000300000004000302623300000100040262340101010a0001000100250a010000030a01
0000000000000001000000ff000001010200000c00000000000000000000000000000000050300000000000000020000
07000000000000000000000000000000010002000000000001000000010001000001000a0100000100206f6174685f69
6e7075743a6578616d706c652e70625f766172696e745f6c656e0000
"#

/- Kyza/blxl 429149e, jxl/encode/modular.blood:190-192. Standalone
   public @oath entry, using values.len for the length, without the
   surrounding inline and overflow attributes. Captured original.bir
   from `goals --safety --plan-out`.

BSD 3-Clause License

Copyright (c) 2026 Kyza
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its
   contributors may be used to endorse or promote products derived from
   this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
-/
private def viewHex := r#"
4249520121187838365f36342d756e6b6e6f776e2d6c696e75782d676e7502000000000001187838365f36342d756e6b
6e6f776e2d6c696e75782d676e7501009bb5afd682da91bafc01feafcb94b4f3f8a041f9bd93f2e7c0c8d046a3dbd188
8cb79db18c01050002020701020301000000000000000100019403b20109000000000000000000000000000000000000
030000000000000500020500030000000000000000000000000002050002000000000000000102010002050003000000
00000000000000000102010002050000000109010000000102000000000000000002066c6f63616c30000200066c6f63
616c31010300010300066c6f63616c3002040100000001066c6f63616c31030201010000020574656d70320101000000
090203030401030101010500026230030001034001000000000102020001000102220201000000000101050303170201
000001030203000001026231020001080004020200000000010823020004000000040002026232030102050001000107
220501000000010206000001020501010105220600010205010100000001052302000600000004000302623300000100
040262340101010700020001002507020000030701000000000000000000ff0000010103000000090000000000000000
000200000005030000000000000002000002000000000001000300000000000000010000000100010000010007010000
01001d6f6174685f696e7075743a6578616d706c652e6d6f645f7533325f6174000100000000
"#

-- Check the reconstructed path against independent packet execution.
-- These point checks have no role in the universal proofs above.
private def varint (label : String) (f : Family) (hex : String) (depth : Nat) : IO Unit := do
  let src ← image "pb_varint_len" hex
  let some m := V31.decodeModule src.bytes | throw (IO.userError s!"{label}: decode")
  let some a := Recursion.Side.select m src.name 512 | throw (IO.userError s!"{label}: selection")
  require s!"{label}: method" (match a with
    | .loop .. => f == Family.loop
    | .calls .. => f == Family.calls
    | _ => false)
  let x := 16384
  let args := Scalar.Bounded.inputs x
  let q : LoopsAdequacy.Report.Query Nat :=
    ⟨.frozen,Scalar.Bounded.inputs,(· = x),fun _ => depth,fun _ e => e = .returned (.word 3)⟩
  let answer := LoopsAdequacy.Report.run .frozen args depth a
  require s!"{label}: reconstructed path" (Scalar.witnessOk (a.signature.params.map Prod.snd) [x] &&
    answer.normal && answer.value == 3 && !(LoopsAdequacy.Report.run .frozen args (depth-1) a).normal)
  require s!"{label}: execution" (Counter.observe m a.signature args .frozen 128 == some (.normal 3))
  let expected := subject f ⟨Cert.le 8 x,Cert.le 8 3⟩ src
  replay label f ((q.task m a).job f expected)

private def view : IO Unit := do
  let src ← image "mod_u32_at" viewHex
  let some p := Immutable.decode src.bytes | throw (IO.userError "views: decode")
  let some b := Immutable.recover p none | throw (IO.userError "views: recover")
  let words := [9,20,7]
  let xs : Immutable.Inputs := [.view none words,.u64 1]
  let answer := b.run (Immutable.views xs) Immutable.Callee.absent.run (Immutable.scalars xs) 0
  require "views: reconstructed path" (decide (p.main.name = src.name ∧ p.leaves = [] ∧
    Immutable.Total.eligible p xs) && answer.normal && answer.value == 20)
  require "views: execution" (Immutable.runSteps p.code 128 (Immutable.start xs) == some (.normal 20))
  let domain := Cert.le 8 words.length ++ words.flatMap (Cert.le 4) ++ Cert.le 8 1
  let expected := subject .views ⟨domain,Cert.le 4 20⟩ src
  let task := View.task p .absent b (fun _ => 0) (· = xs) (fun _ n => n = 20)
  replay "mod_u32_at view" .views (task.job .views expected)

def run : IO Unit := do
  varint "pb_varint_len loop" .loop loopHex 3
  varint "pb_varint_len recursion" .calls recursiveHex 2
  view

end Checks.LoopsAdequacyGate

def main : IO Unit := Checks.LoopsAdequacyGate.run
