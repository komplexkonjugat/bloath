import Oath.Wasm.Wrappers.ABI

namespace Oath.Wasm.Structural.Wrappers
open Linear
set_option backward.match.sparseCases false

def latch : Seq := [(.globalGet 0,[]),(i64 0,[.i64]),(.numeric 0x51,[.i64,.i64])]

def gateCode (body : Seq) (i : Nat) (e : Record) :=
  ops body ++ [.branchIf .empty] ++ raise i e ++ [.finish]

def gateOK (c : Site) (rest : List Instr) (body : Seq) (i : Nat) (e : Record) :=
  let tail := raise i e ++ .finish::rest
  ready c (.branchIf .empty::tail) body && c.ready (.branchIf .empty::tail) [.i32] &&
    passes c tail rest && ((Point.mk c tail).inside false true).any fun q =>
      decide (q.ops = raise i e ++ [.finish]) && raiseOK q.site [.finish] i e

def guards (s : Space) (d : Linear.Plan) (l : Layout) (i : Nat) (ps : List Field) :=
  ps.flatMap fun p => gateCode (test s d l p) i (record l.id none 4)

def guardsOK (s : Space) (d : Linear.Plan) (l : Layout) (i : Nat) (c : Site) (rest : List Instr) :
    List Field → Bool
  | [] => true
  | p::ps => gateOK c (guards s d l i ps ++ rest) (test s d l p) i (record l.id none 4) &&
      guardsOK s d l i c rest ps

def prologue (g : Image) (l : Layout) (i : Nat) : Option EntrySpec → List Instr
  | none => []
  | some e => prefixOps [latch] ++ guards g.space (g.plan l) l i e.params

def latchOK (c : Site) (rest : List Instr) :=
  prefixOK c rest [latch] && ((Point.mk c (.unreachable::.finish::rest)).inside false true).any
    fun q => decide (q.ops = [.unreachable,.finish])

def prologueOK (g : Image) (l : Layout) (i : Nat) (c : Site) (rest : List Instr) :
    Option EntrySpec → Bool
  | none => true
  | some e => latchOK c (guards g.space (g.plan l) l i e.params ++ rest) &&
    guardsOK g.space (g.plan l) l i c rest e.params

variable {s : Space} {d : Linear.Plan} {l : Layout} {g : Image} {ns : List Nat} {ps : List Field}
  {c : Site} {ls : Locals} {fs : List Frame} {r : Ram} {i : Nat} {e : Record} {body : Seq}
  {rest : List Instr} {t u : State}

theorem FaultPath.before (lead : Leads t u) (bad : FaultPath r.mem u e) : FaultPath r.mem t e := by
  obtain ⟨_,_,_,a,b,done⟩ := bad
  exact ⟨_,_,_,lead a,b,done⟩

theorem gate_pass (env : Context c r ls fs) (ok : gateOK c rest body i e)
    (flow : Flow c r ls [] body r ls [flag 0]) :
    Leads (r.run c ls fs (gateCode body i e ++ rest) []) (r.run c ls fs rest []) := by
  simp only [gateOK,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨checks,mid⟩,skip⟩,_⟩ := ok
  obtain ⟨_,_,go⟩ := flow.run env checks mid
  simp only [gateCode,List.append_assoc,List.cons_append,List.nil_append]
  exact go.thenDo (Linear.pass env mid skip)

theorem gate_fail (env : Context c r ls fs) (room : 16 ≤ r.mem.size)
    (link : coldOK c.m i) (ok : gateOK c rest body i e)
    (flow : Flow c r ls [] body r ls [flag 1]) :
    FaultPath r.mem (r.run c ls fs (gateCode body i e ++ rest) []) e := by
  simp only [gateOK,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨checks,mid⟩,_⟩,taken⟩ := ok
  obtain ⟨_,_,go⟩ := flow.run env checks mid
  obtain ⟨q,inside,good⟩ := any_some taken
  obtain ⟨code,valid⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨enter,fn,modEq,_⟩ := Linear.branch (n := 1) rfl inside env mid
  simp only [gateCode,List.append_assoc,List.cons_append,List.nil_append]
  apply FaultPath.before (r := r) (go.thenDo enter)
  unfold Ram.atPoint
  rw [of_decide_eq_true code]
  exact shared (env.move fn modEq) room (modEq.symm ▸ link) valid

theorem guards_result (env : Context c r ls fs) (room : 16 ≤ r.mem.size)
    (link : coldOK c.m i) (ok : guardsOK s d l i c rest ps)
    (rawArgs : Arity d l ns) (live : Readable (d.physical l) (input ns) c ls)
    (floor : s.floor < 2^64) (shape : ps.all (fitsField d l)) :
    let start := r.run c ls fs (guards s d l i ps ++ rest) []
    (ps.all (acceptsRaw s d l ns) → Leads start (r.run c ls fs rest [])) ∧
    (ps.all (acceptsRaw s d l ns) = false → FaultPath r.mem start (record l.id none 4)) := by
  induction ps with
  | nil => exact ⟨fun _ => fun h => h,fun h => nomatch h⟩
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨typ,types⟩ := Bool.and_eq_true_iff.mp shape
    have flow := test_result (r := r) rawArgs live floor typ
    simp only [guards,List.flatMap_cons,List.append_assoc,List.all_cons]
    cases h : acceptsRaw s d l ns p <;> rw [h] at flow
    · exact ⟨fun bad => (nomatch bad),fun _ => gate_fail env room link head flow⟩
    · have skip : Leads _ _ := gate_pass env head flow
      obtain ⟨good,bad⟩ := ih tail types
      exact ⟨fun pass => skip.thenDo (good pass),fun fail => FaultPath.before (r := r) skip (bad fail)⟩

theorem latch_flow (small : r.sp < 2^64) :
    Flow c r ls [] latch r ls [flag (r.sp == 0).toNat] := by
  refine (Flow.sp.seq (.lit (by decide : 0 < 2^64))).seq (.two (ty := .i32) rfl ?_)
  rw [raw_bits small]; rfl

-- Even an embedder which loses the host poison bit cannot re-enter a
-- checked body after the handler has zeroed the private stack pointer.
theorem latched (env : Context c r ls fs) (zero : r.sp = 0) (check : latchOK c rest) :
    ∃ t, Segment (r.run c ls fs (prefixOps [latch] ++ rest) []) t ∧
      t.control = .trapped .unreachable ∧ t.store.poisoned ∧ t.store.memory = some r.mem := by
  obtain ⟨ok,taken⟩ := Bool.and_eq_true_iff.mp check
  simp only [prefixOK,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨checks,mid⟩,_⟩,_⟩ := ok
  have flow := latch_flow (r := r) (c := c) (ls := ls) (by rw [zero]; decide)
  rw [zero] at flow
  obtain ⟨_,_,go⟩ := flow.run env checks mid
  obtain ⟨q,inside,ops⟩ := any_some taken
  obtain ⟨enter,fn,modEq,post⟩ := Linear.branch (n := 1) rfl inside env mid
  have after := env.move fn modEq
  let t := (r.run q.site ls fs [.finish] []).abort .unreachable
  have final : t.typed := Bool.and_eq_true_iff.mpr ⟨after.healthy,rfl⟩
  simp only [prefixOps,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨t,go (enter ?_),rfl,rfl,rfl⟩
  unfold Ram.atPoint
  rw [of_decide_eq_true ops] at post ⊢
  exact .last (issuing (after.typed (xs := []) post) final rfl rfl)

end Oath.Wasm.Structural.Wrappers
