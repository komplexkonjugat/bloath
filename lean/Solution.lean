import OathKernel.Kernel
import OathKernel.Replay
import Oath.BIR.Generic.SafetySound
import Oath.Source.Compose
import Oath.Ground.Ledger
import Oath.Ground.Obligations
import Oath.Wasm.Replay.Source
import Oath.X64.Replay.Source

-- Each proof and its type come from the library alone.
namespace Acceptance
section
open OathKernel GraphCheck Native Adequacy LoopsAdequacy OathKernel.Replay.Counter

theorem kernel : type_of% (@OathKernel.sound) := @OathKernel.sound
theorem graph : type_of% (@graph_sound) := @graph_sound
theorem closed_graph : type_of% (@graph_closed) := @graph_closed
theorem statement : type_of% (@decodeNativeOKS1_canonical) := @decodeNativeOKS1_canonical
theorem okp1 : type_of% (@native_okp1_consumer_sound) := @native_okp1_consumer_sound
theorem okc1 : type_of% (@native_okc1_consumer_sound) := @native_okc1_consumer_sound
theorem scalar_contract : type_of% (@native_checked_contract) := @native_checked_contract
theorem scalar_bounded : type_of% (@native_checked_bounded) := @native_checked_bounded
theorem reference : type_of% (@native_checked_reference) := @native_checked_reference
theorem pinned_spec : type_of% (@native_checked_specification) := @native_checked_specification
theorem loop_contract : type_of% (@native_loop_contract) := @native_loop_contract
theorem recursive_contract : type_of% (@native_recursive_contract) := @native_recursive_contract
theorem immutable : type_of% (@native_immutable) := @native_immutable
theorem counterexample : type_of% (@refutation) := @refutation
theorem ocv1 : type_of% (@contract_refuted) := @contract_refuted
theorem ocv2 : type_of% (@scalar_refuted) := @scalar_refuted
theorem ocv3 : type_of% (@views_refuted) := @views_refuted
end

open Oath BIR.Generic Ground
theorem safety : type_of% (@Safety.sound) := @Safety.sound
theorem batch : type_of% (@Batch.sound) := @Batch.sound
theorem release : type_of% (@BIR.Opt.Release.batch_sound) := @BIR.Opt.Release.batch_sound
theorem compose : type_of% (@Ground.compose) := @Ground.compose
theorem stages : type_of% (@Ground.stages) := @Ground.stages
theorem compose_all : type_of% (@Ground.composeAll) := @Ground.composeAll
theorem grounding : type_of% (@GroundGate.sound) := @GroundGate.sound
theorem hidden : type_of% (@GroundGate.HiddenSidecar.uniform) := @GroundGate.HiddenSidecar.uniform
theorem source : type_of% (@Source.Compose.sound) := @Source.Compose.sound
theorem source_coverage : type_of% (@Source.Compose.coverage) := @Source.Compose.coverage
theorem source_release : type_of% (@Source.Compose.release_sound) := @Source.Compose.release_sound
theorem no_hint : type_of% (@Source.Compose.hidden) := @Source.Compose.hidden

section
open Wasm.LLVM.Fallback
theorem wasm_llvm : type_of% (@fast_sound) := @fast_sound
theorem wasm_structural : type_of% (@structural_sound) := @structural_sound
theorem wasm_fallback : type_of% (@publication) := @publication
end

section
open Wasm.Replay OathKernel.Replay.Ground.Wasm
theorem wasm_adapter : type_of% (@composed_sound) := @composed_sound
theorem wasm_consumer : type_of% (@binding) := @binding
theorem wasm_replay : type_of% (@replayed) := @replayed
end

section
open X64.LLVM.Fallback X64.Replay OathKernel.Replay.Ground.X64
theorem native_llvm : type_of% (@fast_sound) := @fast_sound
theorem native_structural : type_of% (@structural_sound) := @structural_sound
theorem native_fallback : type_of% (@X64.LLVM.Fallback.publication) := @X64.LLVM.Fallback.publication
theorem adapter : type_of% (@composed_sound) := @composed_sound
theorem consumer : type_of% (@binding) := @binding
theorem native_replay : type_of% (@replayed) := @replayed
end

theorem ordered : type_of% (@Ledger.exactInput) := @Ledger.exactInput
theorem duplicate : type_of% (@Ledger.duplicate) := @Ledger.duplicate
theorem required : type_of% (@Ledger.required) := @Ledger.required
theorem delivered : type_of% (@Ledger.delivered) := @Ledger.delivered

end Acceptance
