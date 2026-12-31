import OathKernel.Architecture

namespace Paper

theorem zero_refused : type_of% (@OathKernel.GraphCheck.zero_refused) := @OathKernel.GraphCheck.zero_refused
theorem pin_plan : type_of% (@OathKernel.GraphCheck.pin_plan) := @OathKernel.GraphCheck.pin_plan
theorem literal_binding : type_of% (@OathKernel.GraphCheck.literal_binding) := @OathKernel.GraphCheck.literal_binding
theorem graph_sound : type_of% (@OathKernel.GraphCheck.graph_sound) := @OathKernel.GraphCheck.graph_sound
theorem graph_closed : type_of% (@OathKernel.GraphCheck.graph_closed) := @OathKernel.GraphCheck.graph_closed
theorem consumer_sound : type_of% (@OathKernel.Job.consumer_sound) := @OathKernel.Job.consumer_sound
theorem positive : type_of% (@OathKernel.Job.Advance.positive) := @OathKernel.Job.Advance.positive
theorem replacement : type_of% (@OathKernel.Job.Advance.replacement) := @OathKernel.Job.Advance.replacement
theorem refusal : type_of% (@OathKernel.Job.Degenerate.refusal) := @OathKernel.Job.Degenerate.refusal
theorem authorized : type_of% (@OathKernel.Job.Residual.authorized) := @OathKernel.Job.Residual.authorized
theorem unauthorized : type_of% (@OathKernel.Job.Residual.unauthorized) := @OathKernel.Job.Residual.unauthorized
theorem hidden_iff : type_of% (@OathKernel.LineFramer.hidden_iff) := @OathKernel.LineFramer.hidden_iff
theorem malformed : type_of% (@OathKernel.LineFramer.malformed) := @OathKernel.LineFramer.malformed
theorem skipped_line : type_of% (@OathKernel.LineFramer.skipped_line) := @OathKernel.LineFramer.skipped_line
theorem append_needs_boundary : type_of% (@OathKernel.LineFramer.append_needs_boundary) := @OathKernel.LineFramer.append_needs_boundary
theorem destructive_read : type_of% (@OathKernel.LineFramer.destructive_read) := @OathKernel.LineFramer.destructive_read
theorem witness_swap : type_of% (@OathKernel.LineFramer.witness_swap) := @OathKernel.LineFramer.witness_swap
theorem implementation_swap : type_of% (@OathKernel.LineFramer.implementation_swap) := @OathKernel.LineFramer.implementation_swap

end Paper
