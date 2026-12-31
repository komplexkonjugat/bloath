import Oath.Wasm.LLVM.Fallback.Layout

/- Split the actual loop and if labels, including the back edge and
   the continuation after both ends. The split and every local type
   are checked on the function placed in the generated module. -/
namespace Oath.Wasm.Structural.Complete.Fold
open Oath.Wasm.Structural.Float (slots place)
open Linear (Ram Flow Seq Has Context ops)
open BIR.Generic (sliceWord Code)
set_option backward.match.sparseCases false

def Part.typed (b : Part) (c : Site) (n : Nat) (rest : List Instr) :=
  b.ready c rest && slots (Region.isolated c) n (b.lines.map Float.Line.count).sum

namespace Plan
def leave (g : Plan) := ops g.output.read ++ Float.exitOps
def finish (g : Plan) := ops g.last.code ++ g.leave
def back : List Instr := [.br 1,.finish]
def update (g : Plan) := bump ++ copies 4 g.carry
def save (g : Plan) := ops g.update ++ back
def step (g : Plan) := ops g.body.code ++ g.save
def take (g : Plan) := ops access ++ .nop::g.step
def arms (g : Plan) := g.take ++ [.finish]
def cond (g : Plan) := Instr.branchIf .empty::g.arms
def header (g : Plan) := ops test ++ g.cond
def rest (g : Plan) := g.header ++ .nop::g.finish
def loop (g : Plan) := Instr.loop .empty::g.rest
def initSeq (g : Plan) := start ++ copies 4 g.seed
def enter (g : Plan) := ops g.initSeq ++ g.loop
def code (g : Plan) := ops g.init.code ++ g.enter

def exitOK (g : Plan) (c : Site) :=
  c.ready (.nop::g.finish) [] && g.last.typed c 8 g.leave &&
    Linear.ready c Float.exitOps g.output.read && c.ready Float.exitOps [.i64] &&
    decide (c.fn.sig = signatureOf 3)

def stepOK (g : Plan) (c l d : Site) :=
  decide (d.fn = c.fn ∧ d.m = c.m ∧ jumpTarget d = some ⟨l,g.header⟩) &&
    Linear.ready d (.nop::g.step) access && d.ready (.nop::g.step) [] &&
    decide (d.ty 8 = some .i64) && g.body.typed d 9 g.save &&
    slots d 3 5 && Linear.ready d back g.update && d.ready back []

def entryOK (g : Plan) (c : Site) :=
  g.init.typed c 3 g.enter && slots c 3 5 && Linear.ready c g.loop g.initSeq && c.ready g.loop []

def tests (g : Plan) (c l d : Site) :=
  decide (l.fn = c.fn ∧ l.m = c.m ∧
    (Point.mk c g.rest).inside true true = some ⟨l,g.header⟩ ∧
    (Point.mk l g.arms).inside false true = some ⟨d,g.take⟩ ∧
    (Point.mk l [.finish]).close = some ⟨c,.nop::g.finish⟩) &&
  l.ready g.header [] && Linear.ready l g.cond test && l.ready g.cond [.i32] &&
  Linear.passes l g.arms [.finish] && l.ready [.finish] []

def ready (g : Plan) (c : Site) :=
  g.entryOK c && g.exitOK c &&
    ((Point.mk c g.rest).inside true true).any fun l =>
      ((Point.mk l.site g.arms).inside false true).any fun d =>
        g.tests c l.site d.site && g.stepOK c l.site d.site
end Plan

variable {g : Plan} {c l d : Site} {ls : Locals} {r : Ram} {i b gain n : Nat}
  {ys as : List Nat} {xs : List Heap.Atom} {s : Src}

theorem Part.startOK {b : Part} {rest : List Instr} (ok : b.typed c n rest) :
    c.ready (ops b.code ++ rest) [] := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok).1).1).2

theorem jump (check : g.tests c l d) (env : Context c r ls []) (lead : Leads t (r.run c ls [] g.loop []))
    (ty : c.ready g.loop []) :
    Float.Fixed t (r.run l ls [] g.header []) := by
  simp only [Plan.tests,Bool.and_eq_true_iff,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨f,m,path,_⟩,ready⟩,_⟩,_⟩,_⟩,_⟩ := check
  obtain ⟨a,split,eq,_⟩ := inside_step path
  have hit := Linear.enter (p := ⟨c,g.rest⟩) (r := r) (ls := ls) (fs := [])
    (back := true) (take := true) split
  rw [← eq] at hit
  exact fixed (lead (.last (issuing (env.typed (xs := []) ty)
    ((env.move f m).typed (xs := []) ready) rfl hit)))

theorem condition (check : g.tests c l d) (exitOK : g.exitOK c) (env : Context l r ls [])
    (ix : Has l ls 3 i) (len : Has l ls 1 n) (small : i < 2^64) (cap : n < 2^64) :
    (i < n → Leads (r.run l ls [] g.header []) (r.run d ls [] g.take [])) ∧
    (¬i < n → Float.Fixed (r.run l ls [] g.header []) (r.run c ls [] g.finish [])) := by
  simp only [Plan.tests,Bool.and_eq_true_iff,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨f,m,_,yes,no⟩,_⟩,ready⟩,cond⟩,pass⟩,endOK⟩ := check
  have path : Flow l r ls [] test r ls [flag (decide (i < n)).toNat] := by
    refine ((Flow.get ix.1 ix.2).seq (.get len.1 len.2)).seq
      (.two (z := (decide (i < n)).toNat) rfl ?_)
    rw [Linear.raw_bits small,Linear.raw_bits cap]; rfl
  obtain ⟨_,_,testRun⟩ := path.run env ready cond
  constructor
  · intro lt
    rw [decide_eq_true lt] at testRun
    exact testRun.thenDo (Linear.branch (n := 1) rfl yes env cond).1
  · intro ge
    rw [decide_eq_false ge] at testRun
    simp only [Plan.exitOK,Bool.and_eq_true_iff] at exitOK
    obtain ⟨⟨⟨⟨pre,work⟩,_⟩,_⟩,_⟩ := exitOK
    have ctx := env.move f.symm m.symm
    exact fixed (testRun (Linear.pass env cond pass ((Linear.close no env endOK).1
      (.last (issuing (ctx.typed (xs := []) pre)
        (ctx.typed (xs := []) (Part.startOK work)) rfl rfl)))))

theorem relocate (inv : Invariant g.a s c ls b ys gain i) (fn : d.fn = c.fn) :
    Invariant g.a s d ls b ys gain i := by
  obtain ⟨a,z,h,j,k,t,vs,get,lanes⟩ := inv
  exact ⟨a,z,has_move h fn,has_move j fn,has_move k fn,has_move t fn,vs,get,data_move lanes fn⟩

theorem fetch (ok : g.stepOK c l d) (env : Context d r ls [])
    (lead : Leads t (r.run d ls [] g.take [])) (ptr : Has d ls 0 b) (index : Has d ls 3 i)
    {a : Nat} (addr : b+4*i < 2^32) (load : r.mem.load (b+4*i) 4 = some a) :
    Context d r (put ls 8 (raw a)) [] ∧ Float.Fixed t (r.run d (put ls 8 (raw a)) [] g.step []) := by
  simp only [Plan.stepOK,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,check⟩,before⟩,ty⟩,work⟩,_⟩,_⟩,_⟩ := ok
  have flow : Flow d r ls [] access r (put ls 8 (raw a)) [] :=
    ((Flow.index (base := some 0) (k := .full) (a := b) ptr index addr).seq
      (.load (k := .full) (off := 0) load)).seq (.set ty)
  obtain ⟨ctx,_,path⟩ := flow.run env check before
  exact ⟨ctx,fixed (lead (path (.last (issuing (ctx.typed (xs := []) before)
    (ctx.typed (xs := []) (Part.startOK work)) rfl rfl))))⟩

theorem shuffle (ty : slots c 3 5) (values : Float.Data (Region.isolated c) ls n 32 xs as)
    (safe : xs.all spare) (len : as.length = 4) (seq : Seq)
    (index : Flow c r ls [] seq r (put ls 3 (raw i)) []) :
    Flow c r ls [] (seq ++ copies 4 xs) r (place (put ls 3 (raw i)) 4 as) [] := by
  have rest : slots c 4 as.length := len.symm ▸ (Bool.and_eq_true_iff.mp ty).2
  exact index.seq (copy_flow (data_write (data_move values rfl) safe (by decide : 3 < 8)) safe
    (by rw [len]; decide) rest)

theorem iterate (check : g.tests c l d) (ok : g.stepOK c l d) (env : Context d r ls [])
    (ix : Has d ls 3 i) (fit : i+1 < 2^64)
    (values : Float.Data (Region.isolated d) ls n 32 g.carry as)
    (safe : g.carry.all spare) (len : as.length = 4) :
    let dst := place (put ls 3 (raw (i+1))) 4 as
    Context l r dst [] ∧ Float.Fixed (r.run d ls [] g.save []) (r.run l dst [] g.header []) := by
  simp only [Plan.stepOK,Plan.tests,Bool.and_eq_true_iff,decide_eq_true_eq] at ok check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fd,md,back⟩,_⟩,_⟩,_⟩,_⟩,ty⟩,ready⟩,endOK⟩ := ok
  obtain ⟨⟨⟨⟨⟨⟨fl,ml,_⟩,headOK⟩,_⟩,_⟩,_⟩,_⟩ := check
  have inc : Flow d r ls [] bump r (put ls 3 (raw (i+1))) [] :=
    (((Flow.get ix.1 ix.2).seq (.lit (by decide : 1 < 2^64))).seq (.add fit)).seq (.set ix.1)
  obtain ⟨ctx,_,path⟩ := (shuffle ty values safe len _ inc).run env ready endOK
  have later := ctx.move (fl.trans fd.symm) (ml.trans md.symm)
  exact ⟨later,fixed (path (.last (issuing (ctx.typed (xs := []) endOK)
    (later.typed (xs := []) headOK) rfl (Linear.restart back))))⟩

end Oath.Wasm.Structural.Complete.Fold
