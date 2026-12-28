import Oath
import Oath.Examples
import Checks.PrimeSpec
import Checks.Multisite
import Checks.Scalars
import Checks.Arrays
import Checks.Storage
import Checks.Aggregates
import Checks.CallStack
import Checks.Floats
import Checks.Simd
import Checks.Certificates
import Checks.LoopCertificates
import Checks.CallCertificates
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Human-readable reports plus a failing check. The allowlist excludes
   admitted proofs and every compiler or native evaluation oracle. -/
#print axioms Oath.Par.diamond
#print axioms Oath.Red.join
#print axioms Oath.Conv.piInj
#print axioms Oath.Conv.univInj
#print axioms Oath.Conv.boolNe
#print axioms Oath.Conv.vectorInj
#print axioms Oath.Conv.listInj
#print axioms Oath.Conv.idInj
#print axioms Oath.Conv.sigmaInj
#print axioms Oath.preservation
#print axioms Oath.Red.preserves
#print axioms Oath.Root.preserves
#print axioms Oath.Model.Code.coherent
#print axioms Oath.Model.below_spec
#print axioms Oath.Model.primitive
#print axioms Oath.Model.fundamental
#print axioms Oath.consistency
#print axioms Oath.extension_consistency
#print axioms Oath.module_consistency
#print axioms Oath.signature_formed
#print axioms Oath.Derives.counts
#print axioms Oath.action_replace
#print axioms Oath.action_up
#print axioms Oath.Red.betaMany
#print axioms Oath.Ty.appMany
#print axioms Oath.checkModule_sound
#print axioms Oath.checkModule_zero
#print axioms Oath.checkModule_consistent
#print axioms Oath.checkModule_prefixes
#print axioms Oath.Derives.no_contradiction
#print axioms Oath.Valid.delta
#print axioms Oath.Red.opaqueSlot
#print axioms Oath.opaque_ne_rigid
#print axioms Oath.Segments.result
#print axioms Oath.Segments.validAfter
#print axioms Oath.Segments.chain
#print axioms Oath.Segments.resume
#print axioms Oath.Segments.table_stack
#print axioms Oath.Segments.afterPart
#print axioms Oath.Segments.finishParts
#print axioms Oath.Segments.Restricts.bind
#print axioms Oath.Segments.Chunk.declareStep
#print axioms Oath.Segments.splitStep
#print axioms Oath.Segments.extend_bindings
#print axioms Oath.Segments.chainBindings
#print axioms Oath.Segments.theoremStep
#print axioms Oath.Segments.closeModule
#print axioms Oath.Term.reloc_rename
#print axioms Oath.Term.reloc_sub
#print axioms Oath.Term.reloc_inst
#print axioms Oath.Embedding.extend
#print axioms Oath.Embedding.widen
#print axioms Oath.Embedding.definition
#print axioms Oath.Embedding.opaque
#print axioms Oath.Lookup.relocate
#print axioms Oath.Par.relocate
#print axioms Oath.Red.relocate
#print axioms Oath.Conv.relocate
#print axioms Oath.Ty.relocate
#print axioms Oath.table_reloc
#print axioms Oath.table_bound
#print axioms Oath.LocalTables.reflect
#print axioms Oath.LocalTables.counts
#print axioms Oath.Derives.relocate
#print axioms Oath.Derives.prefixOf
#print axioms Oath.Derives.binding
#print axioms Oath.Derives.transparency
#print axioms Oath.Graph.imports_iff
#print axioms Oath.Graph.imported_iff
#print axioms Oath.Graph.imported_at
#print axioms Oath.Graph.statement_at
#print axioms Oath.Graph.root_reaches
#print axioms Oath.Graph.ready_at
#print axioms Oath.Graph.slot_injective
#print axioms Oath.Graph.Block.bounds
#print axioms Oath.Segments.chainRelocated
#print axioms Oath.Segments.chainGraph
#print axioms Oath.Segments.afterBlock
#print axioms Oath.Segments.graphResult
#print axioms Oath.checkGraph_sound
#print axioms Oath.checkGraph_zero
#print axioms Oath.checkGraph_prefixes
#print axioms Oath.checkGraph_binding
#print axioms Oath.checkGraph_opaque
#print axioms Oath.Examples.checked
#print axioms Oath.Examples.derivation
#print axioms Oath.Examples.opaque_stuck
#print axioms Oath.Examples.unused_cycle
#print axioms Oath.Examples.wrong_index
#print axioms Oath.Examples.ignored_branch
#print axioms Oath.Examples.diamond_order
#print axioms Oath.Examples.diamond_checked
#print axioms Oath.Examples.diamond_derivable
#print axioms Oath.Examples.diamond_sibling
#print axioms Oath.Examples.diamond_dependency
#print axioms Oath.Examples.diamond_reordered
#print axioms Oath.Model.sound
#print axioms Oath.BIR.denied_iff
#print axioms Oath.BIR.Finishes.progress
#print axioms Oath.BIR.Finishes.deterministic
#print axioms Oath.BIR.Finishes.terminates
#print axioms Oath.BIR.runSteps_sound
#print axioms Oath.BIR.calculate_sound
#print axioms Oath.BIR.explore_sound
#print axioms Oath.BIR.trace_sound
#print axioms Oath.BIR.reconstruct_sound
#print axioms Oath.BIR.checked_def
#print axioms Oath.BIR.checked_root
#print axioms Oath.BIR.canonical_number
#print axioms Oath.BIR.canonical_bit
#print axioms Oath.BIR.canonical_pair
#print axioms Oath.BIR.path_number
#print axioms Oath.BIR.path_bit
#print axioms Oath.BIR.library_of_checked
#print axioms Oath.BIR.Library.product
#print axioms Oath.BIR.Library.remainder
#print axioms Oath.BIR.Library.guarded_rem
#print axioms Oath.BIR.Library.number
#print axioms Oath.BIR.Library.put_denotes
#print axioms Oath.BIR.Library.bytes
#print axioms Oath.BIR.load_store_same
#print axioms Oath.BIR.load_store_other
#print axioms Oath.BIR.Words.sub_fold
#print axioms Oath.BIR.Words.power_denotes
#print axioms Oath.BIR.Words.narrow_denotes
#print axioms Oath.BIR.Words.fold_denotes
#print axioms Oath.BIR.Words.bit
#print axioms Oath.BIR.Words.mask_test
#print axioms Oath.BIR.Words.store_bit
#print axioms Oath.BIR.Library.quotient
#print axioms Oath.BIR.Library.expr
#print axioms Oath.BIR.Library.test
#print axioms Oath.BIR.Library.tree
#print axioms Oath.BIR.Library.total
#print axioms Oath.BIR.Library.correct
#print axioms Oath.BIR.Library.admitted
#print axioms Oath.BIR.Library.onDomain
#print axioms Oath.BIR.Library.mean
#print axioms Oath.BIR.Signed.digit_denotes
#print axioms Oath.BIR.Signed.product
#print axioms Oath.BIR.normal_execution
#print axioms Oath.BIR.denied_execution
#print axioms Oath.BIR.Loop.recover_sound
#print axioms Oath.BIR.Loop.tuple_reads
#print axioms Oath.BIR.Loop.pins_of_checked
#print axioms Oath.BIR.Loop.witness
#print axioms Oath.BIR.Loop.Pins.finite
#print axioms Oath.BIR.Loop.Pins.terminates
#print axioms Oath.BIR.Loop.Pins.exactRun
#print axioms Oath.BIR.Loop.Pins.live
#print axioms Oath.BIR.Loop.Pins.equalRuns
#print axioms Oath.BIR.Loop.Body.denotes
#print axioms Oath.BIR.Loop.normal_execution
#print axioms Oath.BIR.Loop.denied_execution
#print axioms Oath.BIR.Structured.index_sound
#print axioms Oath.BIR.Structured.maximum_first
#print axioms Oath.BIR.Structured.outside
#print axioms Oath.BIR.Structured.memory_sound
#print axioms Oath.BIR.Structured.Resumes.install_step
#print axioms Oath.BIR.Structured.walk_sound
#print axioms Oath.BIR.Structured.Path.render_denotes
#print axioms Oath.BIR.Structured.Path.denotes
#print axioms Oath.BIR.Structured.normal_execution
#print axioms Oath.BIR.Structured.denied_execution
#print axioms Oath.BIR.Computation.family_denotes
#print axioms Oath.BIR.Computation.admitted
#print axioms Oath.BIR.Computation.correct
#print axioms Oath.BIR.Contract.checkModule_adequate
#print axioms Oath.BIR.checked_interface
#print axioms Oath.BIR.checked_contract
#print axioms Oath.BIR.checked_bounded
#print axioms Oath.BIR.checked_loop_contract
#print axioms Oath.BIR.checked_loop_bounded
#print axioms Oath.BIR.checked_recursive_contract
#print axioms Oath.BIR.checked_recursive_bounded
#print axioms Oath.BIR.checked_recursive_equiv
#print axioms Oath.BIR.checked_recursive_reference
#print axioms Oath.BIR.checked_source
#print axioms Oath.BIR.checked_specification
#print axioms Oath.BIR.Pin.verified
#print axioms Oath.BIR.Pin.entry_bound
#print axioms Oath.BIR.Pin.wrong_digest
#print axioms Oath.BIR.Contract.refuse_denied
#print axioms Oath.BIR.Frozen.checkGraph_adequate
#print axioms Oath.BIR.Frozen.refuse_mismatch
#print axioms Oath.BIR.Frozen.counter_sound
#print axioms Oath.BIR.Frozen.checkGraph_refutes
#print axioms Oath.BIR.Equiv.sound
#print axioms Oath.BIR.Equiv.checkGraph_adequate
#print axioms Oath.BIR.bodyAt_eq
#print axioms Oath.BIR.checked_immutable
#print axioms Oath.BIR.checked_immutable_pair
#print axioms Oath.BIR.checked_immutable_total
#print axioms Oath.BIR.checked_immutable_counter
#print axioms Oath.BIR.Public.covered
#print axioms Oath.BIR.Public.table_uses
#print axioms Oath.BIR.Public.has_role
#print axioms Oath.BIR.Public.checked_equations
#print axioms Oath.BIR.Public.statement
#print axioms Oath.BIR.Public.Realizes.transport
#print axioms Oath.BIR.Public.Scalar.unique
#print axioms Oath.BIR.Public.scalar_read
#print axioms Oath.BIR.Public.scalar
#print axioms Oath.BIR.Public.scalarPair
#print axioms Oath.BIR.Public.recursive
#print axioms Oath.BIR.Public.recursivePair
#print axioms Oath.BIR.Public.recursiveEdit
#print axioms Oath.BIR.Public.recursiveReferenceEdit
#print axioms Oath.BIR.Public.View.unique
#print axioms Oath.BIR.Public.view_read
#print axioms Oath.BIR.Public.enrich_pinned
#print axioms Oath.BIR.Public.synthesize
#print axioms Oath.BIR.Public.view
#print axioms Oath.BIR.Public.viewPair
#print axioms Oath.BIR.Wire.erase_operation
#print axioms Oath.BIR.Wire.erase_exact
#print axioms Oath.BIR.erase_decode
#print axioms Oath.BIR.Opt.ReadOnly.erase_decode
#print axioms Oath.BIR.Opt.Change.fetch
#print axioms Oath.BIR.Opt.Change.nonidentity
#print axioms Oath.BIR.Opt.arithmetic_defined
#print axioms Oath.BIR.Opt.index_defined
#print axioms Oath.BIR.Opt.replacement
#print axioms Oath.BIR.Opt.Change.step_eq
#print axioms Oath.BIR.Opt.transfer
#print axioms Oath.BIR.Opt.Change.preserve
#print axioms Oath.BIR.Opt.Request.coordinates
#print axioms Oath.BIR.Opt.Request.literal
#print axioms Oath.BIR.Opt.validated
#print axioms Oath.BIR.Opt.validatedView
#print axioms Oath.BIR.Opt.changed
#print axioms Oath.BIR.Opt.changedView
#print axioms Oath.BIR.Opt.scalar_result
#print axioms Oath.BIR.Opt.view_result
#print axioms Oath.BIR.Opt.checked
#print axioms Oath.BIR.Opt.checkedView
#print axioms Oath.BIR.Opt.Release.same
#print axioms Oath.BIR.Opt.Release.scalar_link
#print axioms Oath.BIR.Opt.Release.view_link
#print axioms Oath.BIR.Opt.Release.exact_candidate
#print axioms Oath.BIR.Opt.Release.exact_view
#print axioms Oath.BIR.Opt.Release.linked_view
#print axioms Oath.BIR.Opt.Release.bound_scalar
#print axioms Oath.BIR.Opt.Release.bound_view
#print axioms Oath.BIR.Opt.Release.direct
#print axioms Oath.BIR.Opt.Release.direct_view
#print axioms Oath.BIR.Opt.Release.uncovered
#print axioms Oath.BIR.Opt.Release.gap_excludes
#print axioms Oath.BIR.Opt.Release.view_gap_excludes
#print axioms Oath.BIR.Reference.Front.sound
#print axioms Oath.BIR.Reference.Front.outside
#print axioms Oath.BIR.Reference.excluded
#print axioms Oath.BIR.Reference.entry_denial
#print axioms Oath.BIR.Reference.Interval.truth
#print axioms Oath.BIR.Reference.Request.sound
#print axioms Oath.BIR.Reference.Request.checkGraph_adequate
#print axioms Oath.BIR.Reference.Request.refuse
#print axioms Oath.BIR.Reference.Request.mismatch
#print axioms Oath.BIR.Reference.Request.fault
#print axioms Oath.BIR.Reference.Request.diverges
#print axioms Oath.BIR.Reference.Request.checkGraph_refutes
#print axioms Oath.BIR.Reference.Request.optimized
#print axioms Oath.BIR.Reference.Request.covers
#print axioms Oath.BIR.Reference.Request.bound
#print axioms Oath.BIR.Opt.preserve_all
#print axioms Oath.BIR.Opt.optimized
#print axioms Oath.BIR.Opt.bound_total
#print axioms Oath.BIR.Generic.V31.inventory
#print axioms Oath.BIR.Generic.V31.decode_linked
#print axioms Oath.BIR.Generic.bits_range
#print axioms Oath.BIR.Generic.digit_succ
#print axioms Oath.BIR.Generic.bits_digit
#print axioms Oath.BIR.Generic.Integer.positive
#print axioms Oath.BIR.Generic.Integer.encode_range
#print axioms Oath.BIR.Generic.Integer.encode_nat
#print axioms Oath.BIR.Generic.Integer.encode_value
#print axioms Oath.BIR.Generic.Integer.halves
#print axioms Oath.BIR.Generic.Integer.fits_iff
#print axioms Oath.BIR.Generic.Integer.value_fits
#print axioms Oath.BIR.Generic.Integer.encode_small
#print axioms Oath.BIR.Generic.Integer.encode_negative
#print axioms Oath.BIR.Generic.Integer.value_encode
#print axioms Oath.BIR.Generic.Integer.representable
#print axioms Oath.BIR.Generic.Integer.extend_signed
#print axioms Oath.BIR.Generic.Integer.extend_unsigned
#print axioms Oath.BIR.Generic.Integer.truncate
#print axioms Oath.BIR.Generic.Integer.bitcast
#print axioms Oath.BIR.Generic.calculate_range
#print axioms Oath.BIR.Generic.plain_range
#print axioms Oath.BIR.Generic.checked_exact
#print axioms Oath.BIR.Generic.arithmetic_exact
#print axioms Oath.BIR.Generic.Integer.value_mod
#print axioms Oath.BIR.Generic.wrapping_arithmetic
#print axioms Oath.BIR.Generic.divrem_zero
#print axioms Oath.BIR.Generic.divrem_min
#print axioms Oath.BIR.Generic.divrem_exact
#print axioms Oath.BIR.Generic.shift_excess
#print axioms Oath.BIR.Generic.shift_exact
#print axioms Oath.BIR.Generic.shift_wrap
#print axioms Oath.BIR.Generic.logical_right
#print axioms Oath.BIR.Generic.arithmetic_right
#print axioms Oath.BIR.Generic.bitwise
#print axioms Oath.BIR.Generic.complement_sum
#print axioms Oath.BIR.Generic.complement
#print axioms Oath.BIR.Generic.Integer.order
#print axioms Oath.BIR.Generic.comparisons
#print axioms Oath.BIR.Generic.tick_iff
#print axioms Oath.BIR.Generic.write_frame
#print axioms Oath.BIR.Generic.operand_iff
#print axioms Oath.BIR.Generic.unary_steps
#print axioms Oath.BIR.Generic.binary_step
#print axioms Oath.BIR.Generic.unary_invalid
#print axioms Oath.BIR.Generic.binary_invalid
#print axioms Oath.BIR.Generic.arithmetic_iff
#print axioms Oath.BIR.Generic.arithmetic_success
#print axioms Oath.BIR.Generic.arithmetic_failure
#print axioms Oath.BIR.Generic.index_max
#print axioms Oath.BIR.Generic.entry_denied
#print axioms Oath.BIR.Generic.caller_blame
#print axioms Oath.BIR.Generic.own_blame
#print axioms Oath.BIR.Generic.V31.arithmetic_tags
#print axioms Oath.BIR.Generic.V31.binary_tags
#print axioms Oath.BIR.Generic.V31.negation_tags
#print axioms Oath.BIR.Generic.V31.cast_tags
#print axioms Oath.BIR.Generic.Legacy.profile
#print axioms Oath.BIR.Generic.Legacy.fits
#print axioms Oath.BIR.Generic.Legacy.checked_nat
#print axioms Oath.BIR.Generic.Legacy.binary
#print axioms Oath.BIR.Generic.Legacy.cast
#print axioms Oath.BIR.Generic.Legacy.denial
#print axioms Oath.BIR.Generic.fill_step
#print axioms Oath.BIR.Generic.fill_invalid
#print axioms Oath.BIR.Generic.owned_view
#print axioms Oath.BIR.Generic.slice_view
#print axioms Oath.BIR.Generic.owned_mismatch
#print axioms Oath.BIR.Generic.slice_mismatch
#print axioms Oath.BIR.Generic.slice_lookup
#print axioms Oath.BIR.Generic.length_step
#print axioms Oath.BIR.Generic.checked_index
#print axioms Oath.BIR.Generic.load_iff
#print axioms Oath.BIR.Generic.load_step
#print axioms Oath.BIR.Generic.store_step
#print axioms Oath.BIR.Generic.store_frame
#print axioms Oath.BIR.Generic.read_after_write
#print axioms Oath.BIR.Generic.access_invalid
#print axioms Oath.BIR.Generic.immutable_store
#print axioms Oath.BIR.Generic.shape_invalid
#print axioms Oath.BIR.Generic.index_invalid
#print axioms Oath.BIR.Generic.source_invalid
#print axioms Oath.BIR.Generic.element_invalid
#print axioms Oath.BIR.Generic.V31.instruction_action
#print axioms Oath.BIR.Generic.V31.immutable_refused
#print axioms Oath.BIR.Generic.V31.borrowed_write
#print axioms Oath.BIR.Generic.V31.slice_binding
#print axioms Oath.BIR.Generic.V31.inout_store
#print axioms Oath.BIR.Generic.V31.inout_open
#print axioms Oath.BIR.Generic.V31.Layout.inout_shape
#print axioms Oath.BIR.Generic.V31.fill_decode
#print axioms Oath.BIR.Generic.V31.length_decode
#print axioms Oath.BIR.Generic.V31.load_decode
#print axioms Oath.BIR.Generic.V31.store_decode
#print axioms Oath.BIR.Generic.Legacy.index_step
#print axioms Oath.BIR.Generic.Legacy.fill
#print axioms Oath.BIR.Generic.Legacy.load
#print axioms Oath.BIR.Generic.Legacy.store
#print axioms Oath.BIR.Generic.FP.halfway
#print axioms Oath.BIR.Generic.FP.below_half
#print axioms Oath.BIR.Generic.FP.above_half
#print axioms Oath.BIR.Generic.FP.ofWidth_iff
#print axioms Oath.BIR.Generic.FP.mag_lt
#print axioms Oath.BIR.Generic.FP.sign_lt
#print axioms Oath.BIR.Generic.FP.infinity_lt
#print axioms Oath.BIR.Generic.FP.nan_lt
#print axioms Oath.BIR.Generic.FP.negate_lt
#print axioms Oath.BIR.Generic.FP.pack_lt
#print axioms Oath.BIR.Generic.FP.round_lt
#print axioms Oath.BIR.Generic.FP.root_lt
#print axioms Oath.BIR.Generic.FP.binary_lt
#print axioms Oath.BIR.Generic.FP.comparison_lt
#print axioms Oath.BIR.Generic.FP.math_lt
#print axioms Oath.BIR.Generic.FP.toInt_lt
#print axioms Oath.BIR.Generic.FP.convert_lt
#print axioms Oath.BIR.Generic.FP.sign_mag
#print axioms Oath.BIR.Generic.FP.negate_twice
#print axioms Oath.BIR.Generic.FP.Op.eval_width
#print axioms Oath.BIR.Generic.FP.Op.step
#print axioms Oath.BIR.Generic.FP.Op.refused
#print axioms Oath.BIR.Generic.FP.move_iff
#print axioms Oath.BIR.Generic.FP.binary_iff
#print axioms Oath.BIR.Generic.FP.math_iff
#print axioms Oath.BIR.Generic.FP.bitcast_roundtrip
#print axioms Oath.BIR.Generic.V31.float_literal
#print axioms Oath.BIR.Generic.V31.float_unary
#print axioms Oath.BIR.Generic.V31.float_binary
#print axioms Oath.BIR.Generic.V31.float_convert
#print axioms Oath.BIR.Generic.V31.floatCast_range
#print axioms Oath.BIR.Generic.V31.floatCast_checked
#print axioms Oath.BIR.Generic.V31.floatCast_frame
#print axioms Oath.BIR.Generic.V31.floatBits_adequate
#print axioms Oath.BIR.Generic.Simd.read_iff
#print axioms Oath.BIR.Generic.Simd.readMask_iff
#print axioms Oath.BIR.Generic.Simd.mask_roundtrip
#print axioms Oath.BIR.Generic.Simd.binary_at
#print axioms Oath.BIR.Generic.Simd.select_at
#print axioms Oath.BIR.Generic.Simd.binary_words
#print axioms Oath.BIR.Generic.Simd.select_words
#print axioms Oath.BIR.Generic.Simd.reduce_order
#print axioms Oath.BIR.Generic.Simd.move_iff
#print axioms Oath.BIR.Generic.Simd.splat_iff
#print axioms Oath.BIR.Generic.Simd.binary_iff
#print axioms Oath.BIR.Generic.Simd.select_iff
#print axioms Oath.BIR.Generic.Simd.reduce_iff
#print axioms Oath.BIR.Generic.Simd.eval_typed
#print axioms Oath.BIR.Generic.Simd.step
#print axioms Oath.BIR.Generic.Simd.refused
#print axioms Oath.BIR.Generic.Simd.refuses_next
#print axioms Oath.BIR.Generic.V31.FloatOp.sound
#print axioms Oath.BIR.Generic.V31.simd_transport
#print axioms Oath.BIR.Generic.V31.Lanes.adequate
#print axioms Oath.BIR.Generic.V31.view_load_decode
#print axioms Oath.BIR.Generic.V31.Layout.floatView_sound
#print axioms Oath.BIR.Generic.V31.view_length_decode
#print axioms Oath.BIR.Generic.V31.float_indexed
#print axioms Oath.BIR.Generic.V31.floatRead_sound
#print axioms Oath.BIR.Generic.V31.floatWrite_sound
#print axioms Oath.BIR.Generic.V31.unmodeled_row
#print axioms Oath.BIR.Generic.V31.Layout.recordBuffer_sound
#print axioms Oath.BIR.Generic.V31.recordLength_sound
#print axioms Oath.BIR.Generic.borrow_frame
#print axioms Oath.BIR.Generic.V31.borrowedRead_adequate
#print axioms Oath.BIR.Generic.Loans.bracket
#print axioms Oath.BIR.Generic.Memory.restore
#print axioms Oath.BIR.Generic.Memory.unwind_frame
#print axioms Oath.BIR.Generic.Memory.frame
#print axioms Oath.BIR.Generic.Memory.region_iff
#print axioms Oath.BIR.Generic.Memory.exclusive
#print axioms Oath.BIR.Generic.Memory.loan_frame
#print axioms Oath.BIR.Generic.loan_view
#print axioms Oath.BIR.Generic.loan_buffer
#print axioms Oath.BIR.Generic.loan_store
#print axioms Oath.BIR.Generic.loan_bufSet
#print axioms Oath.BIR.Generic.inactive_ticket
#print axioms Oath.BIR.Generic.loan_refused
#print axioms Oath.BIR.Generic.Memory.close_child
#print axioms Oath.BIR.Generic.Memory.unwind_enter
#print axioms Oath.BIR.Generic.Memory.scope_write
#print axioms Oath.BIR.Generic.Reply.bad_permissions
#print axioms Oath.BIR.Generic.Reply.invoke_scope
#print axioms Oath.BIR.Generic.return_scope
#print axioms Oath.BIR.Generic.request_step
#print axioms Oath.BIR.Generic.assign_iff
#print axioms Oath.BIR.Generic.assign_step
#print axioms Oath.BIR.Generic.assign_frame
#print axioms Oath.BIR.Generic.pure_register
#print axioms Oath.BIR.Generic.pure_slot
#print axioms Oath.BIR.Generic.bufNew_frame
#print axioms Oath.BIR.Generic.buffer_live
#print axioms Oath.BIR.Generic.buffer_mismatch
#print axioms Oath.BIR.Generic.bufLen_step
#print axioms Oath.BIR.Generic.bufField_frame
#print axioms Oath.BIR.Generic.bufGet_iff
#print axioms Oath.BIR.Generic.bufSet_iff
#print axioms Oath.BIR.Generic.bufGet_step
#print axioms Oath.BIR.Generic.bufSet_frame
#print axioms Oath.BIR.Generic.bufRead_after_write
#print axioms Oath.BIR.Generic.buffer_bounds
#print axioms Oath.BIR.Generic.buffer_max
#print axioms Oath.BIR.Generic.buffer_invalid
#print axioms Oath.BIR.Generic.buffer_index_invalid
#print axioms Oath.BIR.Generic.buffer_value_invalid
#print axioms Oath.BIR.Generic.take_frame
#print axioms Oath.BIR.Generic.vacant_slot
#print axioms Oath.BIR.Generic.pureStore_frame
#print axioms Oath.BIR.Generic.replace_length
#print axioms Oath.BIR.Generic.V31.Layout.bufferElem_exact
#print axioms Oath.BIR.Generic.V31.bufNew_decode
#print axioms Oath.BIR.Generic.V31.Layout.inout_word
#print axioms Oath.BIR.Generic.V31.inout_buffer_word
#print axioms Oath.BIR.Generic.V31.inout_object_open
#print axioms Oath.BIR.Generic.V31.bufLen_decode
#print axioms Oath.BIR.Generic.V31.buffer_decode
#print axioms Oath.BIR.Generic.V31.buffer_max_refused
#print axioms Oath.BIR.Generic.V31.wrapper_store
#print axioms Oath.BIR.Generic.Form.unpack_pack
#print axioms Oath.BIR.Generic.item_set
#print axioms Oath.BIR.Generic.item_other
#print axioms Oath.BIR.Generic.gather_field
#print axioms Oath.BIR.Generic.read_after_make
#print axioms Oath.BIR.Generic.extract_step
#print axioms Oath.BIR.Generic.Datum.read_after_write
#print axioms Oath.BIR.Generic.Datum.sibling
#print axioms Oath.BIR.Generic.update_frame
#print axioms Oath.BIR.Generic.sibling_buffer
#print axioms Oath.BIR.Generic.missing_field
#print axioms Oath.BIR.Generic.enum_recovery
#print axioms Oath.BIR.Generic.active_payload
#print axioms Oath.BIR.Generic.payload_refused
#print axioms Oath.BIR.Generic.tag_refused
#print axioms Oath.BIR.Generic.V31.Layout.path_iff
#print axioms Oath.BIR.Generic.V31.field_decode
#print axioms Oath.BIR.Generic.V31.field_load
#print axioms Oath.BIR.Generic.V31.field_store
#print axioms Oath.BIR.Generic.V31.makeFields_decode
#print axioms Oath.BIR.Generic.V31.tuple_decode
#print axioms Oath.BIR.Generic.V31.record_decode
#print axioms Oath.BIR.Generic.V31.extract_decode
#print axioms Oath.BIR.Generic.V31.enum_decode
#print axioms Oath.BIR.Generic.V31.tag_decode
#print axioms Oath.BIR.Generic.V31.payload_decode
#print axioms Oath.BIR.Generic.V31.variant_load
#print axioms Oath.BIR.Generic.Legacy.pair_make
#print axioms Oath.BIR.Generic.Legacy.pair_project
#print axioms Oath.BIR.Generic.Initializer.children_iff
#print axioms Oath.BIR.Generic.Initializer.words_iff
#print axioms Oath.BIR.Generic.Initializer.node_iff
#print axioms Oath.BIR.Generic.Initializer.builds_iff
#print axioms Oath.BIR.Generic.Initializer.eval_iff
#print axioms Oath.BIR.Generic.array_words
#print axioms Oath.BIR.Generic.baked_frame
#print axioms Oath.BIR.Generic.V31.Pool.unplain
#print axioms Oath.BIR.Generic.V31.Pool.leaves
#print axioms Oath.BIR.Generic.V31.Pool.products
#print axioms Oath.BIR.Generic.V31.Pool.record_fields
#print axioms Oath.BIR.Generic.V31.constant_refused
#print axioms Oath.BIR.Generic.V31.baked_decode
#print axioms Oath.BIR.Generic.V31.baked_open
#print axioms Oath.BIR.Generic.V31.baked_unsupported
#print axioms Oath.BIR.Generic.text_iff
#print axioms Oath.BIR.Generic.text_byte
#print axioms Oath.BIR.Generic.strConst_frame
#print axioms Oath.BIR.Generic.strEq_frame
#print axioms Oath.BIR.Generic.strLen_frame
#print axioms Oath.BIR.Generic.strByte_iff
#print axioms Oath.BIR.Generic.strByte_frame
#print axioms Oath.BIR.Generic.strByte_step
#print axioms Oath.BIR.Generic.strByte_bounds
#print axioms Oath.BIR.Generic.strByte_invalid
#print axioms Oath.BIR.Generic.strByte_wide
#print axioms Oath.BIR.Generic.strByte_max
#print axioms Oath.BIR.Generic.V31.strByte_decode
#print axioms Oath.BIR.Generic.V31.strByte_max_refused
#print axioms Oath.BIR.Generic.V31.string_decode
#print axioms Oath.BIR.Generic.drop_frame
#print axioms Oath.BIR.Generic.call_frame
#print axioms Oath.BIR.Generic.V31.call_layer
#print axioms Oath.BIR.Generic.V31.call_refused
#print axioms Oath.BIR.Generic.V31.verified_layer
#print axioms Oath.BIR.Generic.V31.Body.Verified.guard_step
#print axioms Oath.BIR.Generic.V31.guard_frame
#print axioms Oath.BIR.Generic.V31.Body.Verified.frame_step
#print axioms Oath.BIR.Generic.V31.Framed.next
#print axioms Oath.BIR.Generic.V31.Body.Verified.prefix_frame
#print axioms Oath.BIR.Generic.V31.verified_return
#print axioms Oath.BIR.Generic.arguments_frame
#print axioms Oath.BIR.Generic.call_step
#print axioms Oath.BIR.Generic.call_entry
#print axioms Oath.BIR.Generic.resume_frame
#print axioms Oath.BIR.Generic.return_step
#print axioms Oath.BIR.Generic.top_return
#print axioms Oath.BIR.Generic.top_requires
#print axioms Oath.BIR.Generic.requires_after_call
#print axioms Oath.BIR.Generic.interrupt_step
#print axioms Oath.BIR.Generic.open_call
#print axioms Oath.BIR.Generic.V31.matched_iff
#print axioms Oath.BIR.Generic.V31.binding_typed
#print axioms Oath.BIR.Generic.V31.Matched.slots
#print axioms Oath.BIR.Generic.V31.call_typed
#print axioms Oath.BIR.Generic.V31.linked_call
#print axioms Oath.BIR.Generic.V31.call_unresolved
#print axioms Oath.BIR.Generic.V31.external_call
#print axioms Oath.BIR.Generic.leave_depth
#print axioms Oath.BIR.Generic.Reply.aligned
#print axioms Oath.BIR.Generic.guard_depth
#print axioms Oath.BIR.Generic.checked_depth
#print axioms Oath.BIR.Generic.execute_depth
#print axioms Oath.BIR.Generic.Balanced.next
#print axioms Oath.BIR.Generic.step_depth
#print axioms Oath.BIR.Generic.reachable_depth
#print axioms Oath.BIR.Generic.Reachable.append
#print axioms Oath.BIR.Generic.V31.fetch_summary
#print axioms Oath.BIR.Generic.V31.body_fetch
#print axioms Oath.BIR.Generic.V31.internal_step
#print axioms Oath.BIR.Generic.V31.Concrete.reachable
#print axioms Oath.BIR.Generic.V31.summary_return
#print axioms Oath.BIR.Generic.V31.Concrete.project
#print axioms Oath.BIR.Generic.V31.concrete_return
#print axioms Oath.BIR.Generic.V31.result_typed
#print axioms Oath.BIR.Generic.V31.closed_return
#print axioms Oath.BIR.Generic.Legacy.frame_write
#print axioms Oath.BIR.Generic.Legacy.report_call
#print axioms Oath.BIR.Generic.Legacy.report_resume
#print axioms Oath.BIR.Generic.Legacy.report_return
#print axioms Oath.BIR.Generic.Legacy.report_entry
#print axioms Oath.BIR.Generic.Legacy.report_requires
#print axioms Oath.BIR.Generic.Legacy.report_trap
#print axioms Oath.BIR.Generic.V31.EnumSwitch.covered
#print axioms Oath.BIR.Generic.V31.EnumSwitch.validated
#print axioms Oath.BIR.Generic.V31.EnumSwitch.field_exists
#print axioms Oath.BIR.Generic.V31.EnumSwitch.binding
#print axioms Oath.BIR.Generic.V31.EnumSwitch.Checked.keeps
#print axioms Oath.BIR.Generic.V31.EnumSwitch.Checked.sound
#print axioms Oath.BIR.Generic.V31.EnumSwitch.sound
#print axioms Oath.BIR.Generic.V31.EnumSwitch.copied_arity
#print axioms Oath.BIR.Generic.V31.EnumSwitch.copied_sound
#print axioms Oath.BIR.Generic.opaque_step
#print axioms Oath.BIR.Generic.replacement
#print axioms Oath.BIR.Generic.fetch_rewrite
#print axioms Oath.BIR.Generic.promote_idem
#print axioms Oath.BIR.Generic.blame_rewrite
#print axioms Oath.BIR.Generic.execute_rewrite
#print axioms Oath.BIR.Generic.compose
#print axioms Oath.BIR.Generic.same_set
#print axioms Oath.BIR.Generic.commute
#print axioms Oath.BIR.Generic.at_visit
#print axioms Oath.BIR.Generic.step_iff
#print axioms Oath.BIR.Generic.reachable_iff
#print axioms Oath.BIR.Generic.Infinite.visit
#print axioms Oath.BIR.Generic.infinite_iff
#print axioms Oath.BIR.Generic.simultaneous
#print axioms Oath.BIR.Generic.no_new_gap
#print axioms Oath.BIR.Generic.Batch.recovered
#print axioms Oath.BIR.Generic.Batch.scanned
#print axioms Oath.BIR.Generic.Batch.validated
#print axioms Oath.BIR.Generic.Batch.Exact.changed
#print axioms Oath.BIR.Generic.Batch.Exact.buffer
#print axioms Oath.BIR.Generic.Batch.Exact.oneBound
#print axioms Oath.BIR.Generic.Batch.Exact.strByte
#print axioms Oath.BIR.Generic.Batch.scan_permute
#print axioms Oath.BIR.Generic.Batch.permute
#print axioms Oath.BIR.Generic.Batch.request_refuses_next
#print axioms Oath.BIR.Generic.Batch.Exact.safe
#print axioms Oath.BIR.Generic.Batch.sound
#print axioms Checks.Multisite.tick_step
#print axioms Checks.Multisite.walk_reachable
#print axioms Checks.Multisite.passes_iff
#print axioms Checks.Multisite.visit
#print axioms Checks.Multisite.refused
#print axioms Checks.Multisite.exit_reached
#print axioms Checks.Multisite.unsafe_among_safe
#print axioms Checks.Multisite.proof_gap
#print axioms Checks.Multisite.opaque_reply
#print axioms Checks.Multisite.opaque_index
#print axioms Checks.Multisite.late_visit
#print axioms Checks.Multisite.vec_decode
#print axioms Checks.Multisite.vec_refusal
#print axioms Checks.Multisite.borrow_decode
#print axioms Checks.Multisite.borrow_refusal
#print axioms Checks.Multisite.window_refusal
#print axioms Checks.Multisite.record_decode
#print axioms Checks.Multisite.stale_buffer
#print axioms Checks.Multisite.data_decode
#print axioms Checks.Multisite.data_frames
#print axioms Checks.Multisite.floatCast_decode
#print axioms Checks.Multisite.floatCast_refusal
#print axioms Checks.Multisite.float_decode
#print axioms Checks.Multisite.float_refusal
#print axioms Checks.Multisite.floatBits_decode
#print axioms Checks.Multisite.floatBits_refusal
#print axioms Checks.Multisite.lanes_decode
#print axioms Checks.Multisite.lanes_refusal
#print axioms Checks.Multisite.enum_decode
#print axioms Checks.Multisite.copied_decode
#print axioms Checks.Multisite.copied_refusal
#print axioms Checks.Multisite.enum_refusal
#print axioms Checks.Multisite.inactive_payload
#print axioms Checks.Multisite.string_decode
#print axioms Checks.Multisite.drop_decode
#print axioms Checks.Multisite.stale_drop
#print axioms Checks.Multisite.stale_string
#print axioms Checks.Multisite.call_decode
#print axioms Checks.Multisite.call_denied
#print axioms Checks.Multisite.unknown_return
#print axioms Checks.Scalars.reached
#print axioms Checks.Scalars.linked_reached
#print axioms Checks.Scalars.overflow
#print axioms Checks.Scalars.words
#print axioms Checks.Scalars.invalid
#print axioms Checks.Scalars.caller
#print axioms Checks.Scalars.wrong_blame
#print axioms Checks.Arrays.drive_reached
#print axioms Checks.Arrays.linked_reached
#print axioms Checks.Arrays.rows
#print axioms Checks.Arrays.slot_writes
#print axioms Checks.Arrays.malformed
#print axioms Checks.Arrays.refusals
#print axioms Checks.Storage.invalid
#print axioms Checks.Storage.rows
#print axioms Checks.Storage.parameter_rows
#print axioms Checks.Storage.object_guard
#print axioms Checks.Storage.independent
#print axioms Checks.Storage.scopes
#print axioms Checks.Aggregates.field_rows
#print axioms Checks.Aggregates.baked_rows
#print axioms Checks.Aggregates.string_rows
#print axioms Checks.Aggregates.byte_reached
#print axioms Checks.CallStack.recursive_return
#print axioms Checks.CallStack.wrong_resume
#print axioms Checks.CallStack.stack_controls
#print axioms Checks.CallStack.replies
#print axioms Checks.CallStack.open_replies
#print axioms Checks.CallStack.helper_return
#print axioms Checks.Floats.arithmetic
#print axioms Checks.Floats.comparisons
#print axioms Checks.Floats.math_results
#print axioms Checks.Floats.cast_results
#print axioms Checks.Floats.transport_bits
#print axioms Checks.Floats.memory
#print axioms Checks.Floats.malformed
#print axioms Checks.Floats.open_guard
#print axioms Checks.Floats.converted_index
#print axioms Checks.Simd.arithmetic
#print axioms Checks.Simd.mask_select
#print axioms Checks.Simd.reduction_order
#print axioms Checks.Simd.transport_bits
#print axioms Checks.Simd.malformed
#print axioms Checks.Simd.open_guard
#print axioms Oath.BIR.Generic.Execution.prepend
#print axioms Oath.BIR.Generic.Execution.next
#print axioms Oath.BIR.Generic.Execution.suffix
#print axioms Oath.BIR.Generic.Execution.terminates
#print axioms Oath.BIR.Generic.Execution.finish
#print axioms Oath.BIR.Generic.Execution.unique
#print axioms Oath.BIR.Generic.Execution.deterministic
#print axioms Oath.BIR.Generic.Execution.closed
#print axioms Oath.BIR.Generic.Execution.no_request
#print axioms Oath.BIR.Generic.Execution.first_fault
#print axioms Oath.BIR.Generic.Execution.selected
#print axioms Oath.BIR.Generic.Checked.roots
#print axioms Oath.BIR.Generic.Checked.mean
#print axioms Oath.BIR.Generic.Roots.unique
#print axioms Oath.BIR.Generic.Scalar.Pred.invert_eval
#print axioms Oath.BIR.Generic.Scalar.Clause.short_circuit
#print axioms Oath.BIR.Generic.Scalar.Clause.guard_eval
#print axioms Oath.BIR.Generic.Scalar.divide_eval
#print axioms Oath.BIR.Generic.Scalar.binary_pass
#print axioms Oath.BIR.Generic.Scalar.apply_sound
#print axioms Oath.BIR.Generic.Scalar.step_sound
#print axioms Oath.BIR.Generic.Scalar.walk_sound
#print axioms Oath.BIR.Generic.Scalar.initial_valid
#print axioms Oath.BIR.Generic.Scalar.reconstruct_sound
#print axioms Oath.BIR.Generic.Scalar.compact_denotes
#print axioms Oath.BIR.Generic.Scalar.half
#print axioms Oath.BIR.Generic.Scalar.capacity
#print axioms Oath.BIR.Generic.Scalar.fits
#print axioms Oath.BIR.Generic.Scalar.division
#print axioms Oath.BIR.Generic.Scalar.divmod
#print axioms Oath.BIR.Generic.Scalar.power
#print axioms Oath.BIR.Generic.Scalar.narrow
#print axioms Oath.BIR.Generic.Scalar.zip
#print axioms Oath.BIR.Generic.Scalar.Num.denotes
#print axioms Oath.BIR.Generic.Scalar.Pred.denotes
#print axioms Oath.BIR.Generic.Scalar.branch_denotes
#print axioms Oath.BIR.Generic.Scalar.sub_render
#print axioms Oath.BIR.Generic.Scalar.render_denotes
#print axioms Oath.BIR.Generic.Scalar.admitted
#print axioms Oath.BIR.Generic.Scalar.correct
#print axioms Oath.BIR.Generic.Scalar.onDomain
#print axioms Oath.BIR.Generic.Scalar.Promise.sound
#print axioms Oath.BIR.Generic.Scalar.witness_represents
#print axioms Oath.BIR.Generic.Scalar.instantiate
#print axioms Oath.BIR.Generic.Scalar.linked
#print axioms Oath.BIR.Generic.Scalar.Total.refuse
#print axioms Oath.BIR.Generic.Scalar.Total.closed
#print axioms Oath.BIR.Generic.Scalar.Contract.Point.total
#print axioms Oath.BIR.Generic.Scalar.Contract.sound
#print axioms Oath.BIR.Generic.Scalar.Contract.adequate
#print axioms Oath.BIR.Generic.Scalar.Bounded.sound
#print axioms Oath.BIR.Generic.Scalar.Bounded.adequate
#print axioms Oath.BIR.Generic.Scalar.malformed
#print axioms Oath.BIR.Generic.Scalar.different_roots
#print axioms Oath.BIR.Generic.Scalar.reject_root
#print axioms Oath.BIR.Generic.Scalar.Contract.refuse_root
#print axioms Oath.BIR.Generic.Scalar.Contract.at_link
#print axioms Oath.BIR.Generic.Scalar.Contract.refuse_denied
#print axioms Oath.BIR.Generic.Scalar.Contract.refuse_undefined
#print axioms Oath.BIR.Generic.Scalar.Contract.refuse_promise
#print axioms Oath.BIR.Generic.Scalar.Contract.refuse_fault
#print axioms Oath.BIR.Generic.Scalar.Contract.refuse_request
#print axioms Oath.BIR.Generic.Scalar.Bounded.refuse_root
#print axioms Oath.BIR.Generic.Scalar.Bounded.refuse
#print axioms Checks.Certificates.double_spec
#print axioms Checks.Certificates.order
#print axioms Checks.Certificates.reordered_refused
#print axioms Checks.Certificates.altered_refused
#print axioms Checks.Certificates.observed_stop
#print axioms Checks.Certificates.wrong_branch
#print axioms Checks.Certificates.runs
#print axioms Oath.BIR.Generic.Loops.Cond.invert_eval
#print axioms Oath.BIR.Generic.Loops.Word.rhs_eval
#print axioms Oath.BIR.Generic.Loops.Item.lift_valid
#print axioms Oath.BIR.Generic.Loops.Item.lift_datum
#print axioms Oath.BIR.Generic.Loops.indexGuard_iff
#print axioms Oath.BIR.Generic.Loops.Word.sub_code
#print axioms Oath.BIR.Generic.Loops.Bytes.sub_code
#print axioms Oath.BIR.Generic.Loops.Cond.sub_code
#print axioms Oath.BIR.Generic.Loops.Word.denotes
#print axioms Oath.BIR.Generic.Loops.Bytes.denotes
#print axioms Oath.BIR.Generic.Loops.Cond.denotes
#print axioms Oath.BIR.Generic.Loops.Agrees.goto
#print axioms Oath.BIR.Generic.Loops.Agrees.write
#print axioms Oath.BIR.Generic.Loops.Agrees.drop
#print axioms Oath.BIR.Generic.Loops.initial_agrees
#print axioms Oath.BIR.Generic.Loops.gather_schema
#print axioms Oath.BIR.Generic.Loops.capture_read
#print axioms Oath.BIR.Generic.Loops.array_read
#print axioms Oath.BIR.Generic.Loops.inputWords_read
#print axioms Oath.BIR.Generic.Loops.inputWords_eval
#print axioms Oath.BIR.Generic.Loops.words_read
#print axioms Oath.BIR.Generic.Loops.words_length
#print axioms Oath.BIR.Generic.Loops.Element.loaded_word
#print axioms Oath.BIR.Generic.Loops.Agrees.flagArgs
#print axioms Oath.BIR.Generic.Loops.Agrees.data
#print axioms Oath.BIR.Generic.Loops.FirstHit.sub_code
#print axioms Oath.BIR.Generic.Loops.FirstHit.read
#print axioms Oath.BIR.Generic.Loops.FirstHit.sound
#print axioms Oath.BIR.Generic.Loops.gather_read
#print axioms Oath.BIR.Generic.Loops.Agrees.snapshot
#print axioms Oath.BIR.Generic.Loops.Agrees.num
#print axioms Oath.BIR.Generic.Loops.Agrees.bit
#print axioms Oath.BIR.Generic.Loops.Agrees.bytes
#print axioms Oath.BIR.Generic.Loops.emit_sound
#print axioms Oath.BIR.Generic.Loops.scalar_sound
#print axioms Oath.BIR.Generic.Loops.apply_sound
#print axioms Oath.BIR.Generic.Loops.step_sound
#print axioms Oath.BIR.Generic.Loops.check_pass
#print axioms Oath.BIR.Generic.Loops.linked
#print axioms Oath.BIR.Generic.Loops.Resumes.iterate_sound
#print axioms Oath.BIR.Generic.Loops.walk_sound
#print axioms Oath.BIR.Generic.Loops.reconstruct_sound
#print axioms Oath.BIR.Generic.Loops.Item.sub_code
#print axioms Oath.BIR.Generic.Loops.sub_tuple
#print axioms Oath.BIR.Generic.Loops.tuple_reads
#print axioms Oath.BIR.Generic.Loops.sub_render
#print axioms Oath.BIR.Generic.Loops.sub_family
#print axioms Oath.BIR.Generic.Loops.iterate_denotes
#print axioms Oath.BIR.Generic.Loops.render_denotes
#print axioms Oath.BIR.Generic.Loops.family_denotes
#print axioms Oath.BIR.Generic.Loops.pins_of_checked
#print axioms Oath.BIR.Generic.Loops.witness
#print axioms Oath.BIR.Generic.Loops.finite
#print axioms Oath.BIR.Generic.Loops.terminates
#print axioms Oath.BIR.Generic.Loops.exactRun
#print axioms Oath.BIR.Generic.Loops.live
#print axioms Oath.BIR.Generic.Loops.equalRuns
#print axioms Oath.BIR.Generic.Loops.quote_sound
#print axioms Oath.BIR.Generic.Loops.guarded_eval
#print axioms Oath.BIR.Generic.Loops.Contract.goal_sub
#print axioms Oath.BIR.Generic.Loops.Contract.sound
#print axioms Oath.BIR.Generic.Loops.Contract.adequate
#print axioms Oath.BIR.Generic.Loops.Bounded.sound
#print axioms Oath.BIR.Generic.Loops.Bounded.adequate
#print axioms Oath.BIR.Generic.Loops.Progress.bound
#print axioms Oath.BIR.Generic.Loops.Progress.finite
#print axioms Oath.BIR.Generic.Loops.Progress.decreases
#print axioms Oath.BIR.Generic.Loops.Progress.preserves
#print axioms Oath.BIR.Generic.Loops.ranked_execution
#print axioms Oath.BIR.Generic.Loops.nondecreasing
#print axioms Oath.BIR.Generic.Loops.altered_invariant
#print axioms Oath.BIR.Generic.Loops.complete_of_reconstruct
#print axioms Oath.BIR.Generic.Loops.missing_backedge
#print axioms Oath.BIR.Generic.Loops.stale_slot
#print axioms Oath.BIR.Generic.Loops.missing_live
#print axioms Oath.BIR.Generic.Loops.wrong_extent
#print axioms Oath.BIR.Generic.Loops.outside
#print axioms Oath.BIR.Generic.Loops.Contract.refuse_root
#print axioms Oath.BIR.Generic.Loops.Contract.at_link
#print axioms Oath.BIR.Generic.Loops.Contract.refuse_infinite
#print axioms Oath.BIR.Generic.Loops.Bounded.refuse_root
#print axioms Oath.BIR.Generic.Loops.Bounded.at_link
#print axioms Oath.BIR.Generic.Loops.Bounded.refuse
#print axioms Oath.BIR.Generic.Loops.Bounded.refuse_infinite
#print axioms Checks.LoopCertificates.repeated_spec
#print axioms Checks.LoopCertificates.point_spec
#print axioms Checks.LoopCertificates.runs
#print axioms Checks.LoopCertificates.first_adequate
#print axioms Checks.LoopCertificates.refuse_hit
#print axioms Checks.LoopCertificates.refuse_point
#print axioms Checks.LoopCertificates.probe_refuses
#print axioms Oath.BIR.Generic.Family.goal_sub
#print axioms Oath.BIR.Generic.Family.contract_sound
#print axioms Oath.BIR.Generic.Family.sub_args
#print axioms Oath.BIR.Generic.Family.Sound.finish
#print axioms Oath.BIR.Generic.Family.bounded_sound
#print axioms Oath.BIR.Generic.Execution.safe
#print axioms Oath.BIR.Generic.Execution.edited
#print axioms Oath.BIR.Generic.Recursion.read
#print axioms Oath.BIR.Generic.Recursion.Live.write
#print axioms Oath.BIR.Generic.Recursion.Valid.write
#print axioms Oath.BIR.Generic.Recursion.realize_write
#print axioms Oath.BIR.Generic.Recursion.Valid.drop
#print axioms Oath.BIR.Generic.Recursion.realize_drop
#print axioms Oath.BIR.Generic.Recursion.lifted_num
#print axioms Oath.BIR.Generic.Recursion.lifted_pred
#print axioms Oath.BIR.Generic.Recursion.lifted_item
#print axioms Oath.BIR.Generic.Recursion.Live.lift
#print axioms Oath.BIR.Generic.Recursion.Valid.lift
#print axioms Oath.BIR.Generic.Recursion.realize_lift
#print axioms Oath.BIR.Generic.Recursion.bind_result
#print axioms Oath.BIR.Generic.Recursion.bind_sound
#print axioms Oath.BIR.Generic.Recursion.num_read
#print axioms Oath.BIR.Generic.Recursion.Valid.num
#print axioms Oath.BIR.Generic.Recursion.bit_read
#print axioms Oath.BIR.Generic.Recursion.scalar_sound
#print axioms Oath.BIR.Generic.Recursion.apply_sound
#print axioms Oath.BIR.Generic.Recursion.step_sound
#print axioms Oath.BIR.Generic.Recursion.linked
#print axioms Oath.BIR.Generic.Recursion.initial_valid
#print axioms Oath.BIR.Generic.Recursion.formal_valid
#print axioms Oath.BIR.Generic.Recursion.actual_sound
#print axioms Oath.BIR.Generic.Recursion.pushed
#print axioms Oath.BIR.Generic.Recursion.resumed
#print axioms Oath.BIR.Generic.Recursion.output_sound
#print axioms Oath.BIR.Generic.Recursion.check_pass
#print axioms Oath.BIR.Generic.Recursion.walk_sound
#print axioms Oath.BIR.Generic.Recursion.recur_sound
#print axioms Oath.BIR.Generic.Recursion.entry_sound
#print axioms Oath.BIR.Generic.Recursion.reconstruct_sound
#print axioms Oath.BIR.Generic.Recursion.close_sound
#print axioms Oath.BIR.Generic.Recursion.pins_of_checked
#print axioms Oath.BIR.Generic.Recursion.sub_render
#print axioms Oath.BIR.Generic.Recursion.Body.sub_stepTerm
#print axioms Oath.BIR.Generic.Recursion.Body.sub_entryTerm
#print axioms Oath.BIR.Generic.Recursion.Body.sub_withDepth
#print axioms Oath.BIR.Generic.Recursion.Body.sub_family
#print axioms Oath.BIR.Generic.Recursion.apply_next
#print axioms Oath.BIR.Generic.Recursion.Body.apply_entry
#print axioms Oath.BIR.Generic.Recursion.Body.apply_step
#print axioms Oath.BIR.Generic.Recursion.Body.apply_family
#print axioms Oath.BIR.Generic.Recursion.render_denotes
#print axioms Oath.BIR.Generic.Recursion.recur_denotes
#print axioms Oath.BIR.Generic.Recursion.Body.denotes
#print axioms Oath.BIR.Generic.Recursion.quote_sound
#print axioms Oath.BIR.Generic.Recursion.Contract.adequate
#print axioms Oath.BIR.Generic.Recursion.checked_extensions
#print axioms Oath.BIR.Generic.Recursion.Bounded.sound
#print axioms Oath.BIR.Generic.Recursion.Bounded.adequate
#print axioms Oath.BIR.Generic.Recursion.Comparison.sound
#print axioms Oath.BIR.Generic.Recursion.Comparison.adequate
#print axioms Oath.BIR.Generic.Recursion.Side.linked
#print axioms Oath.BIR.Generic.Recursion.Side.constant_sound
#print axioms Oath.BIR.Generic.Recursion.Side.quote_sound
#print axioms Oath.BIR.Generic.Recursion.Side.sound
#print axioms Oath.BIR.Generic.Recursion.Endpoint.scalar_eval
#print axioms Oath.BIR.Generic.Recursion.Endpoint.loop_eval
#print axioms Oath.BIR.Generic.Recursion.Prefix.branch_refuses
#print axioms Oath.BIR.Generic.Recursion.Prefix.denial_sound
#print axioms Oath.BIR.Generic.Recursion.Prefix.above
#print axioms Oath.BIR.Generic.Recursion.Prefix.outside
#print axioms Oath.BIR.Generic.Recursion.Prefix.scalar
#print axioms Oath.BIR.Generic.Recursion.Prefix.loop
#print axioms Oath.BIR.Generic.Recursion.Prefix.calls
#print axioms Oath.BIR.Generic.Recursion.Side.denies
#print axioms Oath.BIR.Generic.Recursion.Direct.sound
#print axioms Oath.BIR.Generic.Recursion.Direct.adequate
#print axioms Oath.BIR.Generic.Recursion.demanded
#print axioms Oath.BIR.Generic.Recursion.Progress.bound
#print axioms Oath.BIR.Generic.Recursion.Progress.decreases
#print axioms Oath.BIR.Generic.Recursion.nondecreasing
#print axioms Oath.BIR.Generic.Recursion.unchanged
#print axioms Oath.BIR.Generic.Recursion.sibling
#print axioms Oath.BIR.Generic.Recursion.wrong_caller
#print axioms Oath.BIR.Generic.Recursion.Contract.refuse_root
#print axioms Oath.BIR.Generic.Recursion.Contract.at_link
#print axioms Oath.BIR.Generic.Recursion.Contract.refuse_infinite
#print axioms Oath.BIR.Generic.Recursion.Contract.refuse_fault
#print axioms Oath.BIR.Generic.Recursion.Contract.refuse_depth
#print axioms Oath.BIR.Generic.Recursion.Bounded.refuse_root
#print axioms Oath.BIR.Generic.Recursion.Bounded.at_link
#print axioms Oath.BIR.Generic.Recursion.Bounded.refuse
#print axioms Oath.BIR.Generic.Recursion.Bounded.refuse_infinite
#print axioms Checks.CallCertificates.observed_stop
#print axioms Checks.CallCertificates.runs
#print axioms Checks.CallCertificates.recede_point
#print axioms Checks.CallCertificates.stationary_refused
#print axioms Checks.CallCertificates.rise_spec
#print axioms Checks.CallCertificates.field_spec
#print axioms Checks.CallCertificates.refuse
#print axioms Oath.BIR.Generic.Immutable.decoded
#print axioms Oath.BIR.Generic.Immutable.narrow_iff
#print axioms Oath.BIR.Generic.Immutable.Borrowed.stable
#print axioms Oath.BIR.Generic.Immutable.Borrowed.write
#print axioms Oath.BIR.Generic.Immutable.initial_sound
#print axioms Oath.BIR.Generic.Immutable.lift_word
#print axioms Oath.BIR.Generic.Immutable.lift_cond
#print axioms Oath.BIR.Generic.Immutable.bind_sound
#print axioms Oath.BIR.Generic.Immutable.snapshot_sound
#print axioms Oath.BIR.Generic.Immutable.uniform_of_recover
#print axioms Oath.BIR.Generic.Immutable.read_word
#print axioms Oath.BIR.Generic.Immutable.call_args
#print axioms Oath.BIR.Generic.Immutable.load_word
#print axioms Oath.BIR.Generic.Immutable.access_sound
#print axioms Oath.BIR.Generic.Immutable.check_pass
#print axioms Oath.BIR.Generic.Immutable.walk_sound
#print axioms Oath.BIR.Generic.Immutable.visits_sound
#print axioms Oath.BIR.Generic.Immutable.recover_sound
#print axioms Oath.BIR.Generic.Immutable.pins_of_checked
#print axioms Oath.BIR.Generic.Immutable.quote_has
#print axioms Oath.BIR.Generic.Immutable.quote_closed
#print axioms Oath.BIR.Generic.Immutable.Pins.sequence
#print axioms Oath.BIR.Generic.Immutable.Pins.length
#print axioms Oath.BIR.Generic.Immutable.Pins.elements
#print axioms Oath.BIR.Generic.Immutable.Pins.read
#print axioms Oath.BIR.Generic.Immutable.Pins.trunc
#print axioms Oath.BIR.Generic.Immutable.Pins.readTest
#print axioms Oath.BIR.Generic.Immutable.Pins.callTest
#print axioms Oath.BIR.Generic.Immutable.Pins.legal
#print axioms Oath.BIR.Generic.Immutable.Pins.specialize
#print axioms Oath.BIR.Generic.Immutable.sub_render
#print axioms Oath.BIR.Generic.Immutable.Effect.denotes
#print axioms Oath.BIR.Generic.Immutable.render_denotes
#print axioms Oath.BIR.Generic.Immutable.Body.sub_family
#print axioms Oath.BIR.Generic.Immutable.Body.apply_family
#print axioms Oath.BIR.Generic.Immutable.Body.denotes
#print axioms Oath.BIR.Generic.Immutable.leaf_denotes
#print axioms Oath.BIR.Generic.Immutable.leaf_implements
#print axioms Oath.BIR.Generic.Immutable.Callee.selected
#print axioms Oath.BIR.Generic.Immutable.Callee.covered
#print axioms Oath.BIR.Generic.Immutable.Callee.sound
#print axioms Oath.BIR.Generic.Immutable.linked
#print axioms Oath.BIR.Generic.Immutable.family_denotes
#print axioms Oath.BIR.Generic.Immutable.Spec.specialize
#print axioms Oath.BIR.Generic.Immutable.Spec.post_sound
#print axioms Oath.BIR.Generic.Immutable.Spec.safe_denotes
#print axioms Oath.BIR.Generic.Immutable.Spec.sound
#print axioms Oath.BIR.Generic.Immutable.Spec.roots_sound
#print axioms Oath.BIR.Generic.Immutable.Spec.adequate
#print axioms Oath.BIR.Generic.Immutable.Spec.refuse
#print axioms Oath.BIR.Generic.Immutable.Spec.swap_sound
#print axioms Oath.BIR.Generic.Immutable.Spec.substitution
#print axioms Oath.BIR.Generic.Immutable.observe_sound
#print axioms Oath.BIR.Generic.Immutable.Spec.counter_sound
#print axioms Oath.BIR.Generic.Immutable.Spec.refutes
#print axioms Oath.BIR.Generic.Immutable.Total.specialize
#print axioms Oath.BIR.Generic.Immutable.Total.adequate
#print axioms Oath.BIR.Generic.Immutable.Total.refuse
#print axioms Oath.BIR.Generic.Execution.transport
#print axioms Oath.BIR.Generic.Immutable.dispatch_relative
#print axioms Oath.BIR.Generic.Immutable.relocate
#print axioms Oath.BIR.Generic.Immutable.Callee.relocate
#print axioms Oath.BIR.Generic.Immutable.Spec.Adequate.relocate
#print axioms Oath.BIR.Generic.Immutable.Total.Adequate.relocate
#print axioms Oath.BIR.Generic.Immutable.batch_change
#print axioms Oath.BIR.Generic.Immutable.Change.preserve
#print axioms Oath.BIR.Generic.Immutable.Borrowed.swapped
#print axioms Oath.BIR.Generic.Immutable.wrong_extent
#print axioms Oath.BIR.Generic.Immutable.wrong_width
#print axioms Oath.BIR.Generic.Immutable.wrong_callee
#print axioms Oath.BIR.Generic.Immutable.read_operands
#print axioms Oath.BIR.Generic.Immutable.stale_read
#print axioms Oath.BIR.Generic.Immutable.above_maximum
#print axioms Oath.BIR.Generic.Immutable.Callee.refuse_leaf
#print axioms Oath.BIR.Generic.Immutable.Spec.at_link
#print axioms Oath.BIR.Generic.Immutable.Spec.refuse_root
#print axioms Oath.BIR.Generic.Immutable.Spec.refuse_signature
#print axioms Oath.BIR.Generic.Immutable.Total.refuse_root
#print axioms Oath.BIR.Generic.Immutable.Spec.refuse_caller
#print axioms Oath.BIR.Generic.Entry.Pin.bound
#print axioms Oath.BIR.Generic.Entry.Pin.changed
#print axioms Oath.BIR.Generic.Entry.Pin.wrong_signature
#print axioms Oath.BIR.Generic.Entry.Pin.wrong_witness
#print axioms Oath.BIR.Generic.Entry.Pin.wrong_mutability
#print axioms Oath.BIR.Generic.Entry.convention
#print axioms Oath.BIR.Generic.Entry.wrong_convention
#print axioms Oath.BIR.Generic.Entry.wrong_slot
#print axioms Oath.BIR.Generic.Recursion.Side.contract_sound
#print axioms Oath.BIR.Generic.Recursion.Side.mathematical_sound
#print axioms Oath.BIR.Generic.Recursion.Side.mathematical_pins
#print axioms Oath.BIR.Generic.Counter.observed
#print axioms Oath.BIR.Generic.Counter.disagrees
#print axioms Oath.BIR.Generic.Counter.linked
#print axioms Oath.BIR.Generic.Counter.contract_trap
#print axioms Oath.BIR.Generic.Counter.point_sound
#print axioms Oath.BIR.Generic.Counter.mathematical_failure
#print axioms Oath.BIR.Generic.Counter.reference_failure
#print axioms Oath.BIR.Generic.Specification.adequate
#print axioms Oath.BIR.Generic.Specification.bound
#print axioms Oath.BIR.Generic.Specification.sound
#print axioms Oath.BIR.Generic.Specification.changed_reference
#print axioms Oath.BIR.Generic.Specification.wrong_constructor
#print axioms Oath.BIR.Generic.Specification.wrong_admission
#print axioms Oath.BIR.Generic.Specification.wrong_domain
#print axioms Oath.BIR.Generic.Specification.wrong_digest
#print axioms Oath.BIR.Generic.Specification.wrong_bodies
#print axioms Oath.BIR.Generic.Specification.wrong_roots
#print axioms Oath.BIR.Generic.Specification.wrong_equality
#print axioms Checks.Primes.bounded_spec
#print axioms Checks.Primes.loop_adequate
#print axioms Checks.Primes.pairs_iff
#print axioms Checks.Primes.recurrence
#print axioms Checks.Primes.count_denotes
#print axioms Checks.Primes.interprets
#print axioms Checks.Primes.adequate
#print axioms Checks.Primes.substitution
#print axioms Checks.Primes.refuted
#print axioms Checks.Primes.mask_refuted

-- Specialize both sides of the parametric correspondence to the actual
-- old transition functions, for arbitrary inputs. Their sparse matchers
-- and List indexing import choice. Keep the instance check here, so all
-- the generic theorems and their dependencies retain the strict audit.
open Lean Elab Command Oath.BIR Oath.BIR.Generic.Legacy in
run_cmd liftTermElabM do
  let rules ← `(show ArrayRules memoryStep from by
    constructor
    · intro s d n r v h
      delta memoryStep
      simp only [h]
    · intro s d slot r b o n a i array ix
      delta memoryStep
      simp only [array,ix]
      cases b <;> rfl
    · intro s slot r src b o n a i v array ix value
      delta memoryStep
      simp only [array,ix,value]
      cases b <;> rfl)
  let e ← Term.elabTerm rules none
  Term.synthesizeSyntheticMVarsNoPostponing
  if let .error _ := Kernel.check (← getEnv) {} (← instantiateMVars e) then
    throwError "legacy memory equations rejected by the kernel"
  logInfo "Checked the memoryStep equations"

open Lean Elab Command Oath.BIR Oath.BIR.Generic.Legacy in
run_cmd liftTermElabM do
  let rules ← `(show ∀ p mode depth, PairRules (fun s => s.frame.fetch p s.id)
      (step p mode depth) from by
    intro p mode depth
    constructor
    · intro s d x y a b op left right
      delta step
      simp only [op,left,right]
    · intro s d slot high a b op pair
      delta step
      simp only [op,pair])
  let e ← Term.elabTerm rules none
  Term.synthesizeSyntheticMVarsNoPostponing
  if let .error _ := Kernel.check (← getEnv) {} (← instantiateMVars e) then
    throwError "legacy tuple and projection equations rejected by the kernel"
  logInfo "Checked the step equations for tuple and project"

open Lean Elab Command Oath.BIR Oath.BIR.Generic.Legacy in
run_cmd liftTermElabM do
  let rules ← `(show CallRules (fun p f i => f.fetch p i) step from by
    constructor
    · intro p mode depth s d g r o a op arg
      have eq : argument (Value.word a) = Generic.Legacy.one a := by
        unfold argument Generic.Legacy.one
        congr 1
        funext x
        cases x with
        | reg => rfl
        | slot i => cases i <;> rfl
      delta step
      simp only [op,arg,Stack.enter,eq,push]
    · intro p mode depth id f c rest r v op result
      delta step
      simp only [op,result]; rfl
    · intro p mode depth id f r n op result
      delta step
      simp only [op,result]; rfl
    · intro p mode depth s k o op
      delta step
      simp only [op])
  let e ← Term.elabTerm rules none
  Term.synthesizeSyntheticMVarsNoPostponing
  if let .error _ := Kernel.check (← getEnv) {} (← instantiateMVars e) then
    throwError "legacy call equations rejected by the kernel"
  logInfo "Checked Report call, return, denial and blame equations"

open Lean in
run_cmd
  -- Also check declarations outside the printed selection, including private
  -- lemmas in the imported Oath modules. Use the module of origin because
  -- generated and private names need not begin with the Oath namespace.
  let env ← getEnv
  let mut count : Nat := 0
  for (name,decl) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx.toNat]!
    let constructive := origin == `Oath.BIR.Wire || (`Oath.BIR.Generic).isPrefixOf origin ||
      origin == `Checks.Aggregates || origin == `Checks.CallStack || origin == `Checks.Floats ||
      origin == `Checks.Simd || origin == `Checks.Certificates || origin == `Checks.LoopCertificates ||
      origin == `Checks.CallCertificates ||
      [``Checks.Primes.bounded_spec,``Checks.Primes.loop_adequate].contains name ||
      ([`Checks.Multisite,`Checks.Scalars,`Checks.Arrays,`Checks.Storage].contains origin && decl.isTheorem)
    unless (`Oath).isPrefixOf origin || origin == `Checks.PrimeSpec || constructive do continue
    for ax in ← collectAxioms name do
      if constructive && ax == ``Classical.choice then
        throwError "{name} uses choice in the generic BIR proof"
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
    count := count + 1
  if count == 0 then throwError "expected imported Oath declarations"
  logInfo m!"Audited {count} declarations in Oath, Checks.PrimeSpec and the generic BIR checks"

/- Charge the literal fuel of every closed checker equation in the
   kernel smoke module, including negative cases. A new success or refusal
   has to fit with the rest of the suite. -/
open Lean Oath in
run_cmd
  let env ← getEnv
  let mut fuel := 0
  let mut count := 0
  for (name,decl) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `Oath.Examples do continue
    -- `decide +kernel` generates an auxiliary proof of the same equation.
    if name.isInternal then continue
    let some (_,lhs,_) := decl.type.eq? | continue
    unless [``checkGraph,``checkModule].any lhs.isAppOf do continue
    let n := lhs.getAppArgs[0]!
    let some k := if n.isAppOf ``OfNat.ofNat then n.getAppArgs[1]!.rawNatLit? else n.rawNatLit?
      | throwError "expected a literal fuel allowance for {name}"
    fuel := fuel + k
    count := count + 1
  unless count >= 9 && fuel ≤ 4608 do throwError "unexpected smoke budget: {fuel} for {count} cases"
  logInfo m!"Kernel smoke: {count} checker equations, aggregate allowance {fuel}"
