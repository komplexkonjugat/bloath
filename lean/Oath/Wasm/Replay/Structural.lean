import Oath.Wasm.Replay.LLVM

/- Reconstruct the selected export from the release image. Retain the
   precise raw call, trap record, allocator and memory preconditions.
   The CFG and service cases require a supported terminating BIR call;
   the register case establishes termination for every Wide reply. -/
namespace Oath.Wasm.Replay
open BIR.Generic (Execution Config)
open Ground (Eventually must Path)
open Structural
open LLVM.Fallback (Subject Method selection)
set_option backward.match.sparseCases false

def Functions (a : Meaning) (m : Image) (sym ws bs : Bytes) (p : Complete.Bundle)
    (d : Complete.Parts) :=
  let e := entry m.entry sym ws
  p.entries = [e] ∧ ∀ c, a.dom c → ∀ mem, Wrappers.Input p.cfg e mem c.words c.args →
    ∀ v, Execution m.image.code (c.start m.entry) v → Wrappers.Supported v →
    ∃ t st w, Complete.startWith bs sym mem c.words = some t ∧ a.obs c (.stop st v,w) ∧
      Eventually (must Step) (fun u =>
        Wrappers.Aligned p.cfg p.table (p.module d) m.entry mem u (.stop st v,w) ∧
        ∃ after, u.store.memory = some after ∧
          ∀ i, 16 ≤ i → i < p.cfg.space.floor → after.read i = mem.read i) t

def Registers (a : Meaning) (sym bs : Bytes) (p : Complete.Bundle) (l : Complete.Leaf) :=
  ∀ c, a.dom c → ∀ mem, Complete.Input p l mem c.words →
    ∃ t, Complete.startWith bs sym mem c.words = some t ∧
      let out := fun u => ∃ j x, a.obs c j ∧ sourceOut j (.returned x) ∧ targetOut u (.returned x)
      Eventually (must Step) out t ∧ ∀ n u, Path Step t n u → u.stopped → out u

def Services (a : Meaning) (m : Image) (sym bs : Bytes) (p : Complete.Bundle) (l : Complete.Leaf) :=
  ∀ c, a.dom c → ∀ mem, Complete.Input p l mem c.words → ∀ host, Heap.Contract host →
    ∀ v o, Execution m.image.code (c.start m.entry) v → observes v o →
    ∃ t, Complete.startWith bs sym mem c.words = some t ∧
      let ok := fun u => targetOut u o ∧
        ∃ j, a.obs c j ∧ sourceOut j o ∧ Complete.Services.Final l.p mem u j
      Eventually (must (Heap.Step host)) (fun u => Heap.Denied host t u ∨ ok u) t ∧
      (Heap.Funded host t → Eventually (must (Heap.Step host)) ok t)

def Leaf (a : Meaning) (m : Image) (sym ws bs : Bytes) (p : Complete.Bundle) (k : Complete.Fragment) :=
  ∃ l, p.leaves = [l] ∧ l.entry = entry m.entry sym ws ∧ l.kind = k ∧
    match k with
    | .registers => Registers a sym bs p l
    | .heap => Services a m sym bs p l

def Lowered (a : Meaning) (m : Image) (sym ws bs : Bytes) :=
  ∃ p d, Complete.Supported p d ∧ bs = (p.file d).encode ∧ validate bs = some (p.module d) ∧
    (Functions a m sym ws bs p d ∨ Leaf a m sym ws bs p .registers ∨ Leaf a m sym ws bs p .heap)

variable {a : Meaning} {m : Image} {sym ws bs : Bytes}
  {p : Complete.Bundle} {d : Complete.Parts}

theorem functions (sig : Signature m sym ws)
    (runs : Ground.Refines a (bir ws m.entry m.image.code))
    (b : Complete.Bound ⟨[(m.entry,sym)],[],[],pageSize⟩ m p)
    (h : Complete.Supported p d) : Functions a m sym ws (p.file d).encode p d := by
  have eq := b.symbols
  change [(m.entry,sym)].mapM (BIR.Opt.Release.exportAt m) = some p.entries at eq
  rw [List.mapM_cons,sig] at eq
  have entries := (Option.some.inj eq).symm
  refine ⟨entries,fun c dom mem input v run supported => ?_⟩
  obtain ⟨args,reflect⟩ := runs c dom
  have exec : Execution p.cfg.p.code ((entry m.entry sym ws).start c.args c.mode) v := by
    rw [b.code,arguments_eq args]; exact run
  obtain ⟨st,w,seen⟩ := exec.finish .start
  obtain ⟨t,call,total⟩ := Complete.cfg_execution h (by rw [entries]; exact .head _) input exec supported
  refine ⟨t,st,w,call,reflect _ ?_,total st w seen⟩
  rw [b.code,arguments_eq args] at seen
  exact ⟨seen.wide,_,_,_,rfl⟩

theorem finalOut {j : Config} (h : sourceOut j o) : Stopped j := by
  obtain ⟨ctl,w⟩ := j
  cases ctl with
  | run => cases o <;> contradiction
  | stop => exact ⟨_,_,_,rfl⟩

theorem leaf {k : Complete.Fragment} (sig : Signature m sym ws)
    (runs : Ground.Refines a (bir ws m.entry m.image.code))
    (b : Complete.Bound ⟨[],[(k,m.entry,sym)],[],pageSize⟩ m p)
    (h : Complete.Supported p d) : Leaf a m sym ws (p.file d).encode p k := by
  have trace := b.traces
  change [(k,m.entry,sym)].mapM (Complete.leafAt m m.image.code) = some p.leaves at trace
  rw [List.mapM_cons] at trace
  obtain ⟨l,hit,eq⟩ := Option.bind_eq_some_iff.mp trace
  have leaves := (Option.some.inj eq).symm
  have member : l ∈ p.leaves := by rw [leaves]; exact .head _
  obtain ⟨read,kind,root,code⟩ := Complete.selected hit
  have same := Option.some.inj (read.symm.trans sig)
  have symbol : l.entry.symbol = sym := congrArg BIR.Opt.Release.Export.symbol same
  have initial (c : Call) : l.start c.words c.mode = c.start m.entry := by
    rw [Complete.Leaf.start,root,same]; rfl
  refine ⟨l,leaves,same,kind,?_⟩
  cases k with
  | registers =>
    intro c dom mem input
    obtain ⟨t,call,total,_,all⟩ := Complete.register_exact h member kind input c.mode
    rw [symbol] at call
    have result {u} (ok : Float.Matches l.p.code (l.start c.words c.mode) u) :
        ∃ j x, a.obs c j ∧ sourceOut j (.returned x) ∧ targetOut u (.returned x) := by
      obtain ⟨x,⟨_,j,path,out⟩,done⟩ := ok
      rw [code,initial] at path
      exact ⟨j,x,(runs c dom).2 _ ⟨visited path,finalOut out⟩,out,done⟩
    exact ⟨t,call,strengthen total (fun _ => result),fun n u path done =>
      result (all n u path (fun _ => LLVM.GroundProgress.stopped done))⟩
  | heap =>
    intro c dom mem input host law v o run out
    rw [← code,← initial] at run
    obtain ⟨t,call,total,funded⟩ := Complete.heap_execution h member kind input law run out
    rw [symbol] at call
    have result {u} (ok : targetOut u o ∧ ∃ j, BIR.Generic.Reachable l.p.code
        (l.start c.words c.mode) j ∧ sourceOut j o ∧ Complete.Services.Final l.p mem u j) :
        targetOut u o ∧ ∃ j, a.obs c j ∧ sourceOut j o ∧ Complete.Services.Final l.p mem u j := by
      obtain ⟨hit,j,path,src,final⟩ := ok
      rw [code,initial] at path
      exact ⟨hit,j,(runs c dom).2 _ ⟨path.wide,finalOut src⟩,src,final⟩
    exact ⟨t,call,strengthen total (fun _ => Or.imp_right result),
      fun funds => strengthen (funded funds) (fun _ => result)⟩

theorem lowered {sub : Subject} {method : Method}
    (sig : Signature sub.image sub.symbol ws)
    (dec : BIR.Generic.V31.decodeModule sub.bir = some sub.image)
    (runs : Ground.Refines a (bir ws sub.image.entry sub.image.image.code))
    (words : method ≠ .fold) (ok : LLVM.Fallback.accept sub method bs) :
    Lowered a sub.image sub.symbol ws bs := by
  unfold LLVM.Fallback.accept at ok
  cases method with
  | fold => contradiction
  | cfg | registers | heap =>
    simp only [selection] at ok
    obtain ⟨_,p,d,src,b,h,bytes,pass,_⟩ := Complete.correspondence ok
    cases Option.some.inj (dec.symm.trans src)
    refine ⟨p,d,h,bytes,pass,?_⟩
    rw [bytes]
    first
    | exact .inl (functions sig runs b h)
    | exact .inr (.inl (leaf sig runs b h))
    | exact .inr (.inr (leaf sig runs b h))

end Oath.Wasm.Replay
