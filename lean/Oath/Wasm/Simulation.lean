import Oath.Wasm.Correspondence

namespace Oath.Wasm.Structural
open Oath.BIR (Origin Saved)
open Oath.BIR.Generic (Values Datum Config World Reachable)
set_option backward.match.sparseCases false

variable {p : Program} {m : Module} {l : Layout} {h : Point} {c : Site} {ls : Locals}
  {fs : List Frame} {saved : List (Saved Datum)} {f : BIR.Frame Datum}
  {o : Origin} {rest : List Instr} {fuel n k : Nat} {w : World} {s : BIR.Generic.State}
  {stmt : Statement} {δ : Change}

theorem trap_result (frozen : w.mode = .frozen) :
    sourceOut ((Change.trap k).next p s w o) (.trap k) := by
  simp only [Change.next,BIR.Generic.terminalExit,frozen]
  split
  · split <;> rfl
  · rfl

theorem guard_step {x : Expr} {next : Statement}
    (env : Env c ls fs) (live : Readable l f.get c ls)
    (ready : (Statement.check x k next).ready l c o rest h = true)
    (test : x.eval f.get = some n) :
    let start := c.atOps ls fs ((Statement.check x k next).ops l o ++ rest) []
    let after := c.atOps ls fs (next.ops l o ++ rest) []
    next.ready l c o rest h = true ∧
      (n = 0 → Leads start after) ∧
      (n = 1 → ∃ t, Segment start t ∧ targetOut t (.trap k)) := by
  simp only [Statement.ready,checkIf,Bool.and_eq_true_iff] at ready
  obtain ⟨⟨⟨rx,pre⟩,yes,no⟩,ok⟩ := ready
  obtain ⟨go,mid⟩ := expr_value (xs := []) env live x rx test
  have convert : Leads _ _ := straight (xs := [raw n]) (ys := [flag (raw n).bits]) env mid pre rfl
  have path : Leads (c.atOps ls fs ((Statement.check x k next).ops l o ++ rest) [])
      (c.atOps ls fs (.branchIf .empty::checkTail l o k next rest) [flag (raw n).bits]) := by
    simp only [Statement.ops,checkTail,List.append_assoc,List.cons_append,List.nil_append]
    intro u seg; exact go (convert seg)
  refine ⟨ok,?_,?_⟩
  · rintro rfl u seg
    obtain ⟨q,inside,closed⟩ := any_some no
    obtain ⟨enter,fn,modEq,typed⟩ := branch_entry (n := (raw 0).bits) rfl inside env pre
    obtain ⟨exit,_⟩ := close_step (of_decide_eq_true closed) (env.move fn modEq) typed
    exact path (enter (exit seg))
  · rintro rfl
    obtain ⟨q,inside,good⟩ := any_some yes
    obtain ⟨eq,cold⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨enter,fn,modEq,_⟩ := branch_entry (n := (raw 1).bits) rfl inside env pre
    obtain ⟨t,seg,out⟩ := handler_exact (env.move fn modEq) cold
    refine ⟨t,path (enter ?_),out⟩
    unfold Point.state
    rw [of_decide_eq_true eq]
    exact seg

theorem statement_step (ok : staticOK p m = true) (a : Active p m l h c)
    (env : Env c ls fs) (live : Readable l f.get c ls) (stack : Suspended p m saved fs)
    (frozen : w.mode = .frozen) (ready : stmt.ready l c o rest h = true)
    (cont : stmt.continues = true → walk p l h c f.block fuel (f.pc+1) rest = true)
    (value : Computes p l f.get stmt δ) :
    Advances p m (c.atOps ls fs (stmt.ops l o ++ rest) []) (δ.next p ⟨l.id,f,saved⟩ w o) := by
  induction value with
  | @write n d x kill hx small =>
    obtain ⟨rx,ass⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨go,last⟩ := expr_value (xs := []) env live x rx hx
    obtain ⟨u,path,done⟩ := write_step (w := w) a env live stack ass last (cont rfl) small kill
    rw [Statement.ops,List.append_assoc]
    exact ⟨u,go path,done⟩
  | @forget slot =>
    obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp ready
    refine ⟨_,.last (issuing (env.typed (xs := []) pre) (env.typed (xs := []) post) rfl rfl),
      .inr ⟨_,_,rfl,.atRow a env ?_ stack (cont rfl) (fun seg => seg)⟩⟩
    intro x n src
    simp only at src
    split at src <;> first | contradiction | exact live _ _ src
  | @jump b x eval mem =>
    simp only [Statement.ready,Bool.and_eq_true_iff,decide_eq_true_eq] at ready
    obtain ⟨⟨⟨⟨rx,mid⟩,ty⟩,target⟩,after⟩ := ready
    obtain ⟨path,last⟩ := expr_value (xs := []) env live x rx eval
    obtain ⟨u,seg,done⟩ := jump_step (w := w) a env live stack last mid ty target after mem
    rw [Statement.ops,List.append_assoc]
    exact ⟨u,path seg,done⟩
  | call reads member index arity =>
    exact call_transfer ok a env live stack ready (cont rfl) reads member index arity
  | @ret r n read =>
    obtain ⟨small,_,ty,val⟩ := live.get read
    obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp ready
    have go : Leads _ _ := straight (xs := []) (ys := [raw n]) env pre post (get_word ty val)
    obtain ⟨u,seg,done⟩ := return_step (w := w) (o := o) (f := f) a env stack small post
    exact ⟨u,go seg,done⟩
  | @trap k =>
    obtain ⟨u,seg,out⟩ := handler_exact (r := record l.id o k) (ops := rest) env ready
    exact ⟨u,seg,.inl ⟨_,trap_result frozen,out⟩⟩
  | pass test _ ih =>
    obtain ⟨valid,go,_⟩ := guard_step env live ready test
    obtain ⟨u,seg,done⟩ := ih valid cont
    exact ⟨u,go rfl seg,done⟩
  | fail test =>
    obtain ⟨u,seg,out⟩ := (guard_step env live ready test).2.2 rfl
    exact ⟨u,seg,.inl ⟨_,trap_result frozen,out⟩⟩

def Words (v : Values) := ∀ x d, v x = some d → ∃ n, d = .word n ∧ n < 2^64

-- This is the scalar obligation at a single BIR instruction.
def Local (p : Program) (i : Config) :=
  ∀ (s : BIR.Generic.State) (w : World), Reachable p.code i (.run s,w) →
    Words s.frame.get → ∀ l ∈ p.functions, s.id = l.id →
    ∀ row, BIR.Generic.fetch p.code (BIR.Generic.point s) = some row →
    links p l row.action = true → ∀ stmt, lower p.functions row.action = some stmt →
      w.mode = .frozen ∧ ∃ δ, Computes p l s.frame.get stmt δ ∧
        edge p.code (.run s,w) (δ.next p s w row.origin)

theorem advance {i : Config} {t : State} (ok : staticOK p m = true) (localOk : Local p i)
    (visit : Reachable p.code i (.run s,w)) (atRow : Running p m t s) :
    ∃ j u, edge p.code (.run s,w) j ∧ Segment t u ∧ Matches p m u j := by
  cases atRow with
  | @atRow l h c ls fs frame saved rest fuel _ a env live stack ready lead =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨row,hit,after⟩ := any_some ready
      obtain ⟨stmt,low,body⟩ := any_some after
      simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true] at body
      obtain ⟨⟨⟨dest,eq⟩,valid⟩,cont⟩ := body
      have words : Words frame.get := by
        intro x d read
        obtain ⟨n,rfl,lt,_⟩ := live x _ read
        exact ⟨n,rfl,lt⟩
      obtain ⟨frozen,δ,value,step⟩ := localOk _ _ visit words l a.link.member rfl row hit dest stmt low
      obtain ⟨u,seg,done⟩ := statement_step (fuel := fuel) ok a env live stack frozen valid
        (fun more => cont.resolve_left (by simp [more])) value
      refine ⟨_,u,step,lead ?_,done⟩
      conv => lhs; arg 4; rw [eq]
      exact seg

def boundaries {i : Config} (ok : staticOK p m = true) (localOk : Local p i) :
    Boundaries p.code where
  cut t j := Reachable p.code i j ∧ Matches p m t j
  advance := by
    rintro t j ⟨visit,done | ⟨s,w,rfl,live⟩⟩
    · exact .inl done
    · obtain ⟨j,u,step,seg,after⟩ := advance ok localOk visit live
      exact .inr ⟨j,u,step,seg,.step visit step,after⟩

end Oath.Wasm.Structural
