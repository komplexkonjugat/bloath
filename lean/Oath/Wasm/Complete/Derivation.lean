import Oath.Wasm.Complete.Source

/- A supported layout gives the operand stack at each instruction,
   resolved functions and local indices, and bounds on the fields.
   The witnesses below do not require a successful emitter, a parsed
   module, an execution of Wasm or a verdict of either validator. -/
namespace Oath.Wasm.Structural.Complete
open BIR.Generic (Paired)
open Wrappers (Sibling)
set_option backward.match.sparseCases false

inductive StackAt (m : Module) (s : Signature) (b : Body) :
    Validation.Context → List Instr → Prop where
  | last {c : Validation.Context} : m.opOK s b .finish → c.outer = [] → c.stack.ends c.goal →
      StackAt m s b c [.finish]
  | next {c d : Validation.Context} {op more} : m.opOK s b op →
      c.advance m s b op = some d → StackAt m s b d more → StackAt m s b c (op::more)

theorem StackAt.inference {m : Module} {s : Signature} {b : Body}
    {c : Validation.Context} {ops : List Instr} (h : StackAt m s b c ops) : infer m s b c ops := by
  induction h with
  | last op empty ends =>
    rw [infer,op,empty,ends]; rfl
  | @next c d op more ok step rest ih =>
    cases more with
    | nil => contradiction
    | cons x xs =>
      rw [infer,ok,step]; exact ih

structure File.Layout (f : File) : Prop where
  pages : f.pages ≤ 65536
  types : f.types.length < 2^32
  signatures : ∀ s ∈ f.types, s.params.length < 2^32 ∧ s.results.length < 2^32
  exports : f.names.length < 2^32
  names : ∀ e ∈ f.names, File.nameOK e ∧ f.module.exportOK e
  unique : Module.unique f.names
  functions : f.code.length < 2^32
  sibling : ∀ x ∈ f.others, Octets x.bytes
  sections : f.sizes
  bodies : ∀ x ∈ f.generated, representable x.2
  locals : ∀ x ∈ f.signatures.zip f.code,
    x.2.locals.foldl (fun n g => n + g.1) x.1.params.length < 2^32
  stacks : ∀ x ∈ f.signatures.zip f.code,
    StackAt f.module x.1 x.2 ⟨Validation.live [],x.1.effect.push,[x.1.effect.push],[]⟩ x.2.ops

theorem File.Layout.bounds {f : File} (h : f.Layout) : f.fits := by
  have sigs : f.types.all File.sigOK := List.all_eq_true.mpr fun s mem =>
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.signatures s mem).1,
      decide_eq_true (h.signatures s mem).2⟩
  simp only [File.fits,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h.pages,h.types⟩,sigs⟩,h.exports⟩,List.all_eq_true.mpr
    (fun e mem => (h.names e mem).1)⟩,h.functions⟩,List.all_eq_true.mpr h.sibling⟩,
    List.all_eq_true.mpr h.bodies⟩,h.sections⟩

theorem File.Layout.typing {f : File} (h : f.Layout) : f.typed := by
  rw [File.typed,Bool.and_eq_true_iff,Bool.and_eq_true_iff]
  refine ⟨⟨h.unique,List.all_eq_true.mpr (fun e mem => (h.names e mem).2)⟩,
    List.all_eq_true.mpr ?_⟩
  rintro ⟨s,b⟩ mem
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.locals _ mem),(h.stacks _ mem).inference⟩

structure Derivation (p : Bundle) (d : Parts) : Prop where
  eligible : p.eligible
  input : Paired (fun s b => Sibling.read s = some b) p.others d.original
  isolated : ∀ b ∈ d.original, ∀ op ∈ b.ops, ∀ j ∈ (p.module d).targets op,
    p.base ≤ j ∧ j < p.table.handler
  functions : ∃ priv pub, Paired (Internal p.cfg p.table) p.table.calls priv ∧
    Paired (Exported p.cfg p.table) p.entries pub ∧
    d.linear = (signatureOf 3,Wrappers.cold)::(priv ++ pub)
  traces : Paired TracePlan p.leaves d.traces
  layout : (p.file d).Layout
  space : p.cfg.space.valid
  handler : Wrappers.coldOK (p.module d) p.table.handler
  calls : ∀ key ∈ p.table.calls, ∀ l ∈ p.cfg.p.functions,
    number p.cfg.p.functions l.id = some key.1 →
      Wrappers.bodyOK p.cfg p.table (p.module d) (some key.2) none l (p.table.call key)
  exports : ∀ e ∈ p.entries, Wrappers.exportOK p.cfg p.table (p.module d) e
  leaves : ∀ x ∈ (p.leaves.zipIdx (p.place d)).zip d.traces,
    x.1.1.link p.cfg.space p.table.handler (p.module d) x.1.2 x.2

variable {p : Bundle} {d : Parts} {src : Bytes} {s : Selection}

theorem Derivation.support (h : Derivation p d) : Supported p d := by
  obtain ⟨_,_,priv,pub,eq⟩ := h.functions
  refine ⟨collect h.input (fun _ _ ok => ok),eq.symm ▸ vector priv pub,
    collect h.traces (fun _ _ row => row.build),h.eligible,?_,h.layout.bounds,h.layout.typing,?_⟩
  · refine List.all_eq_true.mpr fun b hb => List.all_eq_true.mpr fun op ho =>
      List.all_eq_true.mpr fun j hj => ?_
    have range := h.isolated b hb op ho j hj
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true range.1,decide_eq_true range.2⟩
  · refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr h.leaves⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨h.space,h.handler⟩,?_⟩,List.all_eq_true.mpr h.exports⟩
    refine List.all_eq_true.mpr fun key mem => List.all_eq_true.mpr fun l hit => ?_
    rw [Bool.or_eq_true]
    by_cases found : number p.cfg.p.functions l.id = some key.1
    · exact .inr (h.calls key mem l hit found)
    · exact .inl (decide_eq_true found)

-- Byte inputs are the consumer's originals. Values for fs, es and as
-- describe only the v32 ABI and layout of the selected roots and callees.
def FragmentOf (src : Bytes) (s : Selection) (p : Bundle) (d : Parts) :=
  ∃ m fs es leaves, BIR.Generic.V31.decodeModule src = some m ∧
    (s.roots.map Prod.fst).Nodup ∧
    Paired (fun f pair => Linear.readFrame m f.fn = some pair) (s.frames m) fs ∧
    Paired (fun r e => BIR.Opt.Release.exportAt m r = some e) s.functions es ∧
    Paired (fun r a => leafAt m m.image.code r = some a) s.traces leaves ∧
    p = arrange s m m.image.code fs es leaves ∧ Derivation p d

theorem FragmentOf.read (h : FragmentOf src s p d) :
    readProgram src s = some p ∧ Supported p d := by
  obtain ⟨m,fs,es,as,read,distinct,frames,exports,traces,rfl,ok⟩ := h
  refine ⟨?_,ok.support⟩
  rw [readProgram,read,Option.bind_eq_bind,Option.bind_some,Selection.read]
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,Option.bind_eq_some_iff.mpr
    ⟨fs,collect frames (fun _ _ r => r),Option.bind_eq_some_iff.mpr
    ⟨es,collect exports (fun _ _ r => r),Option.bind_eq_some_iff.mpr
    ⟨as,collect traces (fun _ _ r => r),rfl⟩⟩⟩⟩
  unfold guard
  exact ite_eq_left distinct

theorem automatic (h : FragmentOf src s p d) :
    ∃ bs, compile src s = some bs ∧ bs = (p.file d).encode ∧
      parse bs = some (p.module d) ∧ decode bs = some (p.module d) ∧
      validate bs = some (p.module d) ∧ accept src s bs := by
  obtain ⟨read,ok⟩ := h.read
  obtain ⟨hit,parsed,decoded,valid,_⟩ := completeness ok
  have build : compile src s = some (p.file d).encode := by
    rw [compile,read,Option.bind_eq_bind,Option.bind_some]; exact hit
  exact ⟨_,build,rfl,parsed,decoded,valid,binding.mpr build⟩

end Oath.Wasm.Structural.Complete
