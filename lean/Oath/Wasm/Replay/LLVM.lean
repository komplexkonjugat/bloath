import Oath.Wasm.Replay.Batch
import Oath.Wasm.LLVM.Fallback.Build

/- Bridge the actual decoded export to the source arguments. An LLVM
   unit checked with the clean policy has either a terminating register
   simulation or a progressing loop simulation. Keep the distinction. -/
namespace Oath.Wasm.Replay
open BIR.Generic (Config Wide)
open BIR.Opt.Release (Arg)
open Ground (Eventually must Path)
open LLVM (ABI)
open scoped Structural
set_option backward.match.sparseCases false
variable {id : Nat}

def Call.args (c : Call) := c.words.map Arg.word

private theorem positions (ok : Fits ws ns) (i j : Nat) :
    ((((params ws i).map Prod.fst).zip (ns.map Arg.word)).lookup (i+j)).map Arg.datum =
      (lookup ns j).map BIR.Generic.Datum.word := by
  induction ok generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
    cases j with
    | zero =>
      simp only [params,lookup,Nat.add_zero,List.map_cons,List.zip_cons_cons,List.lookup_cons,
        beq_self_eq_true]; rfl
    | succ j =>
      rw [params,List.map_cons,List.map_cons,List.zip_cons_cons,List.lookup_cons]
      have ne := Nat.ne_of_gt (Nat.lt_add_of_pos_right (n := i) (Nat.succ_pos j))
      rw [show (i+j.succ == i) = false from beq_eq_false_iff_ne.mpr ne,
        show i+j.succ = i+1+j from Nat.add_right_comm i j 1]
      exact ih _ _

theorem arguments_eq {c : Call} (h : Fits ws c.words) :
    (entry id symbol ws).start c.args c.mode = c.start id := by
  unfold BIR.Opt.Release.Export.start entry Call.start Call.args
  simp only
  congr 4
  funext l
  cases l with
  | reg => rfl
  | slot i => simpa only [Nat.zero_add,Structural.input] using positions h 0 i

theorem valid {c : Call} (h : Fits ws c.words) : (entry id symbol ws).valid .web c.args := by
  have aux {ns ws} (arg : Fits ws ns) (i : Nat) :
      (ns.map Arg.word).length = (params ws i).length ∧
      ((params ws i).zip (ns.map Arg.word)).all (fun (p,a) => BIR.Opt.Release.accepts .web p.2 a) := by
    induction arg generalizing i with
    | nil => exact ⟨rfl,rfl⟩
    | cons h _ ih =>
      obtain ⟨len,tail⟩ := ih (i+1)
      rw [params,List.map_cons,List.zip_cons_cons,List.all_cons]
      exact ⟨congrArg Nat.succ len,Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.2,tail⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (aux h 0).1,(aux h 0).2⟩

theorem strengthen {step : State → State → Prop} {p q : State → Prop}
    (h : Eventually (must step) p t) (f : ∀ u, p u → q u) : Eventually (must step) q t := by
  induction h with
  | done _ hit => exact .done _ (f _ hit)
  | step _ _ move _ ih => exact .step _ _ move ih

def Direct (a : Meaning) (m : Image) (sym ws bs : Bytes) (abi : ABI) (spec : LLVM.Spec) :=
  ABI.bind m sym = some abi ∧ abi.entry = entry m.entry sym ws ∧
  ∀ c, a.dom c → ∃ t, abi.invoke bs c.args = some t ∧
    Eventually (must Step) (fun u => ∃ y j, y.state = u ∧ a.obs c j ∧ spec.matches c.mode y j) t ∧
    ∀ n u, Path Step t n u → u.stopped → ∃ fuel y j,
      Path LLVM.Trace.step ⟨fuel,{},t⟩ n y ∧ y.state = u ∧ a.obs c j ∧ spec.matches c.mode y j

def Loop (a : Meaning) (m : Image) (sym ws bs : Bytes) (spec : LLVM.Spec) :=
  let e := entry m.entry sym ws
  LLVM.Loops.bindExport m sym = some e ∧ (∃ mem, LLVM.Loops.Geometry bs mem) ∧
    ∀ c, a.dom c → ∀ mem, LLVM.Loops.Geometry bs mem → ∃ t,
      LLVM.Loops.invoke bs e c.args mem = some t ∧
      (∃ link : LLVM.Loops.Simulation m.image.code
        (LLVM.Loops.Goal spec c.mode mem t.store.globals LLVM.Loops.clean),
          link.cut t (c.start m.entry)) ∧
      ∀ n u, Path Step t n u → u.stopped → ∃ j, a.obs c j ∧
        LLVM.Loops.Goal spec c.mode mem t.store.globals LLVM.Loops.clean u j

def Optimized (a : Meaning) (m : Image) (sym ws bs : Bytes) :=
  (∃ abi, Direct a m sym ws bs abi (LLVM.specOf ⟨sym,0,[],0⟩ abi m)) ∨
  Loop a m sym ws bs ⟨m.image.code,m.entry,0,0,.i32⟩

variable {a : Meaning} {m : Image} {sym ws bs : Bytes}

theorem direct {abi : ABI} (sig : Signature m sym ws)
    (runs : Ground.Refines a (bir ws m.entry m.image.code))
    (bind : ABI.bind m sym = some abi)
    (proof : LLVM.Corresponds bs abi (LLVM.specOf ⟨sym,0,[],0⟩ abi m)) :
    Optimized a m sym ws bs := by
  have eq := Option.some.inj ((ABI.bound bind).2.2.2.2.1.symm.trans sig)
  refine .inl ⟨abi,bind,eq,fun c dom => ?_⟩
  obtain ⟨args,reflect⟩ := runs c dom
  have legal : abi.entry.valid .web c.args := by rw [eq]; exact valid args
  have beginCall : abi.entry.start c.args c.mode = c.start m.entry := by
    rw [eq,arguments_eq args]
  obtain ⟨t,call,total⟩ := proof.progress legal c.mode
  refine ⟨t,ABI.invoked.mpr ⟨legal,call⟩,strengthen total ?_,?_⟩
  · rintro u ⟨y,out,n,j,path,done⟩
    rw [beginCall] at path done
    have ⟨_,_,stop,_⟩ := done
    exact ⟨y,j,out,reflect j ⟨visited path,_,_,_,stop⟩,done⟩
  · intro n u path done
    obtain ⟨fuel,y,_,j,trace,out,src,ok⟩ := proof.agree (mode := c.mode) legal call path done
    rw [beginCall] at src
    have ⟨_,_,stop,_⟩ := ok
    exact ⟨fuel,y,j,trace,out,reflect j ⟨visited src,_,_,_,stop⟩,ok⟩

theorem loop {e : LLVM.Loops.Exported} (sig : Signature m sym ws)
    (runs : Ground.Refines a (bir ws m.entry m.image.code))
    (bind : LLVM.Loops.bindExport m sym = some e)
    (proof : LLVM.Loops.Corresponds bs e ⟨m.image.code,m.entry,0,0,.i32⟩ LLVM.Loops.clean) :
    Optimized a m sym ws bs := by
  cases Option.some.inj (sig.symm.trans (LLVM.Loops.boundExport bind).2.2.1)
  refine .inr ⟨bind,proof.1,fun c dom mem geom => ?_⟩
  obtain ⟨args,reflect⟩ := runs c dom
  have mapped : LLVM.Loops.Mapped mem c.args := by
    intro b xs hit
    obtain ⟨_,_,impossible⟩ := List.mem_map.mp hit
    contradiction
  obtain ⟨t,link,call,_,init⟩ := proof.2 c.args (valid args) mem geom mapped c.mode
  rw [arguments_eq args] at init
  refine ⟨t,call,⟨link,init⟩,?_⟩
  intro n u path done
  obtain ⟨k,j,src,ok⟩ := link.execution init path done
  have ⟨_,_,_,_,stop,_⟩ := ok
  exact ⟨j,reflect j ⟨visited src,_,_,_,stop⟩,ok⟩

open LLVM.Fallback (Subject Baseline)

theorem optimized {sub : Subject} {old h}
    (sig : Signature m sub.symbol ws)
    (dec : BIR.Generic.V31.decodeModule sub.bir = some m)
    (runs : Ground.Refines a (bir ws m.entry m.image.code))
    (ok : (Baseline.mk old 0 [] 0 .clean).validate sub bs h) :
    Optimized a m sub.symbol ws bs := by
  simp only [Baseline.validate,Bool.or_eq_true] at ok
  rcases ok with (hit|hit)|hit
  · obtain ⟨_,_,all⟩ := LLVM.Job.bound hit
    obtain ⟨_,_,abi,_,src,_,bind,_,_,_,_,_,proof⟩ := all _ (.head _)
    cases Option.some.inj (dec.symm.trans src)
    exact direct sig runs bind proof
  · obtain ⟨_,_,all⟩ := LLVM.Loops.Job.bound hit
    obtain ⟨_,_,e,_,src,_,bind,_,_,_,_,_,proof⟩ := all _ (.head _)
    cases Option.some.inj (dec.symm.trans src)
    exact loop sig runs bind proof
  · obtain ⟨_,_,_,all⟩ := LLVM.Optimized.Job.bound hit
    obtain ⟨_,_,abi,_,src,_,bind,_,_,_,_,proof⟩ := all _ (.head _)
    cases Option.some.inj (dec.symm.trans src)
    exact direct sig runs bind proof.2

end Oath.Wasm.Replay
