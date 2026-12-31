import Oath.Wasm.Float.Emit

/- The observable result is the actual returned word, including its
   payload. Compare sets of executions, without equating a particular
   engine's reply with the canonical interpreter's reply. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (Code Config Wide)
open Ground (Eventually must Path)
set_option backward.match.sparseCases false

variable {p : Code} {i j : Config} {m : Module} {s t : State} {n a : Nat}
  {g : Image} {bs source : Bytes} {ns : List Nat}

theorem terminal_goal {α : Type} {step : α → α → Prop} {goal : α → Prop} {x y : α}
    (total : Eventually (must step) goal x) (terminal : ∀ z, goal z → ∀ u, ¬step z u)
    (path : Path step x n y) (endPoint : ∀ z, ¬step y z) : goal y := by
  induction total generalizing n with
  | done x ok =>
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,_⟩
    · exact ok
    · exact False.elim (terminal _ ok _ edge)
  | step x _ live _ ih =>
    rcases Ground.first path with ⟨_,rfl⟩|⟨_,_,edge,tail⟩
    · obtain ⟨_,edge⟩ := live.1; exact False.elim (endPoint _ edge)
    · exact ih _ (live.2 _ edge) tail

theorem source_stops (ok : sourceOut j (.returned a)) : ∀ k, ¬Wide p j k := by
  obtain ⟨ctl,w⟩ := j
  cases ctl with
  | run => contradiction
  | stop =>
    intro k edge
    cases edge with
    | canonical h => exact source_final ok h

theorem result_lt (total : Terminates p i) (h : Returns p i a) : a < 2^64 := by
  obtain ⟨_,j,path,out⟩ := h
  obtain ⟨b,lt,eq⟩ := terminal_goal total (fun _ ⟨_,_,ok⟩ => source_stops ok) path (source_stops out)
  obtain ⟨ctl,w⟩ := j
  cases ctl with
  | run => contradiction
  | stop _ e =>
    cases e <;> try contradiction
    next v =>
      cases v <;> try contradiction
      cases eq; cases out; exact lt

def Matches (p : Code) (i : Config) (t : State) :=
  ∃ a, Returns p i a ∧ targetOut t (.returned a)

theorem refinement (total : Terminates p i) (go : Covers s (Returns p i) (answer m)) :
    Eventually (must Step) (Matches p i) s :=
  go.all _ (fun a h => .done _ ⟨a,h,result_lt total h,rfl⟩)

theorem reflect (total : Eventually (must Step) (Matches p i) s) (path : Path Step s n t)
    (stop : ∀ u, ¬Step t u) : Matches p i t :=
  terminal_goal total (fun _ ⟨_,_,out⟩ _ => target_final out) path stop

theorem exact_result (total : Terminates p i) (go : Covers s (Returns p i) (answer m)) :
    Returns p i a ↔ ∃ t, Reaches s t ∧ targetOut t (.returned a) := by
  constructor
  · intro h; exact ⟨_,go.each a h,result_lt total h,rfl⟩
  · rintro ⟨t,⟨_,path⟩,out⟩
    obtain ⟨b,h,lt,eq⟩ := reflect (refinement total go) path (fun _ => target_final out)
    obtain ⟨small,obs⟩ := out
    have same := congrArg Value.bits (List.cons.inj (Control.returned.inj (eq.symm.trans obs))).1
    have equal : b = a := (Linear.raw_bits lt).symm.trans (same.trans (Linear.raw_bits small))
    exact equal ▸ h

-- No source safety or termination hypothesis and no target step bound.
-- Both the root and all fetched rows are those of the decoded link.
theorem correspondence (read : readProgram source = some g) (built : compile source = some bs)
    (args : Admissible g ns) :
    ∃ src target t, BIR.Generic.V31.decodeModule source = some src ∧
      g.p.entry = src.entry ∧ g.p.code = src.image.code ∧
      encode target = some bs ∧ decode bs = some target ∧ target.validated ∧
      start bs runName (ns.map raw) = some t ∧
      let i := initial g.p ns
      Terminates src.image.code i ∧
      Eventually (must Step) (Matches src.image.code i) t ∧
      (∀ a, Returns src.image.code i a ↔ ∃ u, Reaches t u ∧ targetOut u (.returned a)) ∧
      ∀ n u, Path Step t n u → (∀ v, ¬Step u v) → Matches src.image.code i u := by
  obtain ⟨src,_,target,dec,reader,id,code,h,enc,decoded,valid⟩ := compiled built
  cases Option.some.inj (reader.symm.trans read)
  obtain ⟨_,_,_,init,total,go⟩ := launch h args
  have run := refinement total go
  refine ⟨_,_,_,dec,id,code,enc,decoded,valid,init,?_⟩
  rw [← code]
  exact ⟨total,run,fun _ => exact_result total go,fun _ _ => reflect run⟩

end Oath.Wasm.Structural.Float
