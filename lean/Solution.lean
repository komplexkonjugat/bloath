import Oath

-- Each proof and its type come from the library alone.
namespace Acceptance
open Oath BIR.Generic Ground

theorem reduction : type_of% (@Red.join) := @Red.join
theorem conversion : type_of% (@Model.Has.cast) := @Model.Has.cast
theorem core_roots : type_of% (@Checked.roots) := @Checked.roots
theorem specification : type_of% (@Specification.sound) := @Specification.sound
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
open Wasm.Replay
theorem wasm_adapter : type_of% (@composed_sound) := @composed_sound
theorem wasm_consumer : type_of% (@end_to_end) := @end_to_end
theorem wasm_replay : type_of% (@replayed) := @replayed
end

section
open X64.LLVM.Fallback X64.Replay
theorem native_llvm : type_of% (@fast_sound) := @fast_sound
theorem native_structural : type_of% (@structural_sound) := @structural_sound
theorem native_fallback : type_of% (@X64.LLVM.Fallback.publication) := @X64.LLVM.Fallback.publication
theorem adapter : type_of% (@composed_sound) := @composed_sound
theorem consumer : type_of% (@end_to_end) := @end_to_end
theorem native_replay : type_of% (@replayed) := @replayed
end

theorem ordered : type_of% (@Ledger.exactInput) := @Ledger.exactInput
theorem duplicate : type_of% (@Ledger.duplicate) := @Ledger.duplicate
theorem required : type_of% (@Ledger.required) := @Ledger.required
theorem delivered : type_of% (@Ledger.delivered) := @Ledger.delivered

end Acceptance
