import Oath.Wasm.Float.Simulation

/- The entry passes and returns bit patterns. The only prefixed
   instructions in this lowering are nontrapping integer conversions.
   The ordinary decoder and validator check the complete binary. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Paired)
set_option backward.match.sparseCases false

structure Image where
  p : Program
  widths : List Nat

def wordType (types : List BIR.Generic.V31.Kind) (i : Nat) :=
  (BIR.Generic.V31.nth types i).any fun
    | .float w => (FP.ofWidth w).isSome
    | .number t => width t.bits
    | .boolean => true
    | _ => false

def readProgram (source : Bytes) : Option Image := do
  let m ← BIR.Generic.V31.decodeModule source
  let frame ← m.frames.find? (·.fn.id == m.entry)
  let f := frame.fn
  guard (Linear.signatureOK f && wordType m.types f.result)
  let ws ← f.params.mapM fun a => do
    let (_, .word w) ← BIR.Opt.Release.parameter m f a | none
    guard (wordType m.types a.ty)
    return w
  return ⟨⟨m.entry,[],m.image.code⟩,ws⟩

def Image.body (g : Image) :=
  let count := (g.p.code.filter fun (k,_) => k.definition == g.p.entry).length
  trace g.p.code count ⟨g.p.entry,0,0⟩ (arguments g.widths)

def Image.layout (g : Image) : Layout := ⟨g.p.entry,g.widths.length,g.widths.length,0⟩

def moduleOf (g : Image) (b : Body) : Module :=
  {types := [signatureOf g.widths.length], functions := [0], memories := [⟨1,some 1⟩]
   exports := [⟨runName,.func,0⟩]
   code := [⟨[(b.count+1,.i64)],b.ops⟩]}

def instruction : Instr → Option Bytes
  | .saturating k => if k < 8 then some [0xfc,k] else none
  | i => opBytes i

def writeBody (b : Wasm.Body) : Option Bytes := do
  let locals := vecBytes (fun (n,t) => uleb 5 n ++ [valByte t]) b.locals
  return lengthen (locals ++ (← b.ops.mapM instruction).flatten)

def encode (m : Module) : Option Bytes := do
  let bodies ← m.code.mapM writeBody
  return magic ++ sectionBytes 1 (vecBytes signatureBytes m.types) ++
    sectionBytes 3 (vecBytes (uleb 5) m.functions) ++ sectionBytes 5 [1,1,1,1] ++
    sectionBytes 7 (vecBytes exportBytes m.exports) ++ sectionBytes 10 (vecBytes id bodies)

def linked (g : Image) (m : Module) (b : Body) :=
  (m.entry runName).any fun e =>
    e.valid m runName && (m.definition e.root).any fun f =>
      let c := (top m f).site
      decide (f.body.ops = b.ops) && (m.definition f.index == some f) && g.layout.matchesFn c &&
        slots c g.widths.length b.count && c.ready exitOps [.i64] && Linear.ready c exitOps b.code

def emit (g : Image) : Option Bytes := do
  let b ← g.body
  let m := moduleOf g b
  let bs ← encode m
  guard (decide (validate bs = some m) && linked g m b)
  return bs

def compile (source : Bytes) := (readProgram source).bind emit
def check (g : Image) (candidate : Bytes) := decide (emit g = some candidate)

variable {g : Image} {bs other source : Bytes}

theorem emitted (h : emit g = some bs) :
    ∃ b, g.body = some b ∧
      let m := moduleOf g b
      encode m = some bs ∧ decode bs = some m ∧ m.validated ∧ linked g m b := by
  obtain ⟨_,body,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,enc,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ok,eq⟩ := guarded rest
  cases eq
  obtain ⟨valid,link⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨dec,good⟩ := Option.filter_eq_some_iff.mp (of_decide_eq_true valid)
  exact ⟨_,body,enc,dec,good,link⟩

theorem binding (h : emit g = some bs) (ok : check g other) : other = bs :=
  Option.some.inj ((of_decide_eq_true ok).symm.trans h)

theorem compiled (h : compile source = some bs) :
    ∃ m g target, BIR.Generic.V31.decodeModule source = some m ∧ readProgram source = some g ∧
      g.p.entry = m.entry ∧ g.p.code = m.image.code ∧ emit g = some bs ∧
      encode target = some bs ∧ decode bs = some target ∧ target.validated := by
  obtain ⟨g,read,ok⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hit,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,rest⟩ := guarded rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨_,_,enc,dec,valid,_⟩ := emitted ok
  exact ⟨_,_,_,hit,read,rfl,rfl,ok,enc,dec,valid⟩

def Admissible (g : Image) (ns : List Nat) :=
  Paired (fun w a => a < 2^64 ∧ a < 2^w) g.widths ns

variable {ns : List Nat} {c : Site}

theorem Admissible.small (h : Admissible g ns) : ∀ a ∈ ns, a < 2^64 := by
  unfold Admissible at h
  generalize g.widths = ws at h
  induction h with
  | nil => intro _ h; contradiction
  | cons a _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl|tail
    · exact a.1
    · exact ih x tail

theorem initial_live (read : Readable g.layout (input ns) c (params ns)) (args : Admissible g ns) :
    Live (arguments g.widths) c (params ns) (input ns) := by
  rintro (_|i) t get
  · contradiction
  · obtain ⟨w,hit,eq⟩ := Option.map_eq_some_iff.mp get
    cases eq
    have existsArg : ∃ a, lookup ns i = some a ∧ a < 2^w := by
      clear read get
      unfold Admissible at args
      generalize g.widths = ws at args hit
      induction args generalizing i with
      | nil => cases i <;> contradiction
      | cons a _ ih =>
        cases i with
        | zero => cases hit; exact ⟨_,rfl,a.2⟩
        | succ i => exact ih i hit
    obtain ⟨a,found,small⟩ := existsArg
    have value : input ns (.slot i) = some (.word a) := by rw [input,found]; rfl
    obtain ⟨lt,_,ty,has⟩ := read.get value
    exact ⟨_,value,a,rfl,⟨lt,lookup_bound hit,ty,has⟩,small⟩

theorem launch (h : emit g = some bs) (args : Admissible g ns) :
    ∃ m t, decode bs = some m ∧ start bs runName (ns.map raw) = some t ∧
      Terminates g.p.code (initial g.p ns) ∧
      Covers t (Returns g.p.code (initial g.p ns)) (answer m) := by
  obtain ⟨b,body,_,dec,valid,ok⟩ := emitted h
  obtain ⟨e,entry,root⟩ := any_some ok
  obtain ⟨closed,get⟩ := Bool.and_eq_true_iff.mp root
  obtain ⟨f,fn,link⟩ := any_some get
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at link
  obtain ⟨⟨⟨⟨⟨code,defn⟩,layout⟩,types⟩,exitOK⟩,ready⟩ := link
  let m := moduleOf g b
  let c := (top m f).site
  have sig : f.sig = signatureOf g.widths.length := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1).1
  have len := Paired.length_eq args
  obtain ⟨read,_,bindings,paramsOK⟩ := installed layout len.symm args.small
  have calls : Frame.callers c.m result c.fn.sig.effect.push [] := by
    change Frame.callers m result f.sig.effect.push [] = true
    rw [sig]; rfl
  have env : Env c (params ns) [] := ⟨rfl,defn,bindings,paramsOK,calls⟩
  have sim := simulate (s := ⟨g.p.entry,⟨0,0,input ns⟩,[]⟩) env sig exitOK (initial_live read args)
    rfl body types ready {memory := .empty}
  have init : Instance.create m = some (store m) := by
    rw [Instance.create,show m.validated = true from valid]; rfl
  have typed : (State.mk (store m) result (.run (newFrame f ns) [])).typed :=
    env.typed (xs := []) (by change c.ready f.body.ops [] = true; rw [code]; exact sim.1)
  refine ⟨m,⟨store m,result,.run (newFrame f ns) []⟩,dec,?_,sim.2.1,?_⟩
  · unfold start
    rw [dec,Option.bind_eq_bind,Option.bind_some,init,Option.bind_eq_bind,Option.bind_some]
    exact invoke entry closed rfl fn (sig.trans (congrArg signatureOf len)) typed
  · change Covers (c.atOps (params ns) [] f.body.ops []) _ _
    rw [code]; exact sim.2.2

end Oath.Wasm.Structural.Float
