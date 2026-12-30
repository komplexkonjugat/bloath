import Oath.Source.Aggregate.Steps

namespace Oath.Source.Aggregate
open BIR.Generic (World fetch execute enter finish terminalExit bufferView)
open Control (world tick)
set_option backward.match.sparseCases false

variable {q : Context} {w : World} {fn : Nat} {s : Store} {ss : Saved} {rs : Stack}
  {hs : Option Header} {x : Inputs} {vs : BIR.Generic.Values} {fs : Facts} {b : State}
  {i : BIR.Generic.Instruction} {k : Nat}

theorem return_sound (bound : Bound q hs) (fits : Fits x s vs) (stack : Suspended x ss rs)
    (facts : Holds x fs) (hit : fetch q.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) (act : i.action = .ret r)
    (ok : accept q (walk q k) fn hs s ss fs t i.origin (.ret r) = true)
    (edge : Edge w.mode (.run fn x (loops hs) (ss.map BIR.Saved.id) t) b) :
    After q w b (config w fn s vs rs) := by
  cases stack with
  | nil =>
    cases t <;> try contradiction
    rename_i v
    have read : s.get (.reg r) = some v := of_decide_eq_true ok
    cases edge
    let st := machine fn s vs []
    exact ⟨_,.one (tick (st := st) (w := w) (c := .stop st (.returned (v.eval x)))
      (m := w.memory.unwind) hit plain (by simp only [execute,act,st,machine,frame,fits read,finish])),
      .done ⟨st,.returned (v.eval x),rfl,rfl,rfl⟩⟩
  | @push caller values saved rest g d live tail =>
    cases t <;> try contradiction
    rename_i v next
    simp only [accept] at ok
    split at ok <;> try contradiction
    next read =>
      cases edge
      let a := BIR.Saved.mk g (frame caller values) d
      let st := machine fn s vs (a::rest)
      exact ⟨_,.one (tick (st := st) (w := world w (a::rest))
        (c := .run (a.resume rest (v.eval x))) (m := (world w (a::rest)).memory.leave) hit plain
        (by simp only [execute,act,st,machine,frame,fits read])),
        .live bound (live.write _ _ none) tail facts ok⟩

theorem accept_sound (ih : Sound q w (walk q k)) (bound : Bound q hs) (fits : Fits x s vs)
    (stack : Suspended x ss rs) (facts : Holds x fs) (hit : fetch q.code ⟨fn,s.block,s.pc⟩ = some i)
    (plain : i.action.floating = false) {a : Candidate} (act : i.action = a.action)
    (ok : accept q (walk q k) fn hs s ss fs t i.origin a = true)
    (edge : Edge w.mode (.run fn x (loops hs) (ss.map BIR.Saved.id) t) b) :
    After q w b (config w fn s vs rs) := by
  let st := machine fn s vs rs
  let u := world w rs
  cases a with
  | literal d n =>
    exact .before (tick (st := st) (w := u) (m := u.memory) (c := .run (BIR.Generic.write st d n))
      hit plain (by simp only [execute,act,Candidate.action]))
      (ih bound (fits.write (.reg d) (.word n) none) stack facts ok edge)
  | copy d src take =>
    simp only [accept] at ok
    split at ok <;> try contradiction
    next v read =>
      let kill := if take then some src else none
      exact .before (tick (st := st) (w := u) (m := u.memory) (c := .run (st.write d (v.eval x) kill))
        hit plain (by simp only [execute,act,Candidate.action,st,machine,frame,fits read,kill]))
        (ih bound (fits.write d v kill) stack facts ok edge)
  | jump j =>
    exact jump_sound ih bound fits stack facts (tick (st := st) (w := u) (m := u.memory)
      (c := .run (st.goto j)) hit plain (by simp only [execute,act,Candidate.action])) ok edge
  | branch c y n =>
    cases t <;> try contradiction
    simp only [accept] at ok
    split at ok <;> try contradiction
    next read =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      exact branch_sound bound fits stack facts hit plain act read left right edge
  | switch c arms z =>
    cases t <;> try contradiction
    simp only [accept] at ok
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨read,rfl,_⟩ := checks
      obtain ⟨all,other⟩ := Bool.and_eq_true_iff.mp ok
      exact switch_sound bound fits stack facts hit plain act read all other edge
  | operation op r =>
    cases t <;> try contradiction
    simp only [accept] at ok
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨rfl,origin,_,read,just⟩ := checks
      exact perform_sound (r := r) bound fits stack facts hit plain act origin read just ok edge
  | ret r => exact return_sound bound fits stack facts hit plain act ok edge
  | call d width g args data =>
    cases t <;> try contradiction
    simp only [accept] at ok
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨_,eq,_,agree⟩ := checks
      cases eq
      obtain ⟨_,guard,done⟩ := Option.bind_eq_some_iff.mp edge
      cases done
      obtain ⟨vals,get,live⟩ := bind_sound (st := st) fits agree (guarded guard)
      exact ⟨_,.one (tick (st := st) (w := u) (m := u.memory.enter)
        (c := .run (enter st d g vals)) hit plain (by simp only [execute,act,Candidate.action,get])),
        .live bound live (.push fn d fits stack) facts ok⟩
  | drop j =>
    cases t <;> try contradiction
    simp only [accept] at ok
    split at ok <;> try contradiction
    cases edge
    exact ⟨_,.one (tick (st := st) (w := u) (m := u.memory) (c := .run (BIR.Generic.release st j))
      hit plain (by simp only [execute,act,Candidate.action])),
      .live bound (fits.remove (.slot j) none) stack facts ok⟩
  | borrow d j width =>
    cases t <;> try contradiction
    simp only [accept] at ok
    split at ok <;> try contradiction
    next checks =>
      obtain ⟨_,same,_,read⟩ := checks
      rw [same] at edge
      obtain ⟨_,len,done⟩ := Option.bind_eq_some_iff.mp edge
      cases done
      obtain ⟨xs,val,lt⟩ := size_vec len
      let ref := BIR.Generic.Datum.bufferRef j (.word width)
      refine ⟨_,.one (tick (st := st) (w := u) (m := u.memory) (c := .run (st.write (.reg d) ref))
        hit plain ?_),.live bound (fits.remove (.reg d) (some ref)) stack facts ok⟩
      simp [execute,act,Candidate.action,bufferView,st,machine,frame,fits read,val,guard,lt,ref]
  | trap kind =>
    cases t <;> try contradiction
    obtain ⟨rfl,origin,allowed⟩ := of_decide_eq_true ok
    have ne : kind ≠ 4 := by rcases allowed with rfl|rfl <;> decide
    simp only [Edge,step,ne,false_and,ite_false,pure,Option.some.injEq] at edge
    subst b
    refine ⟨_,.one (tick (st := st) (w := u) (m := u.memory.unwind)
      (c := .stop st (.trap kind i.origin)) hit plain ?_),
      .done ⟨st,.trap kind i.origin,by simp only [u,world,Control.restored],by rw [origin],rfl,i,hit,origin⟩⟩
    simp only [execute,act,Candidate.action,terminalExit,ne,ite_false,finish]

theorem walk_sound (q w k) : Sound q w (walk q k) := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok; contradiction
  | succ k ih =>
    intro fn hs s ss x vs rs fs t b bound fits stack facts ok edge
    simp only [walk] at ok
    split at ok <;> try contradiction
    next i hit =>
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      next checks => exact accept_sound ih bound fits stack facts hit checks.2 checks.1 ok edge

theorem match_edge (rel : Related q w a j) (edge : Edge w.mode a b) : After q w b j := by
  cases rel with
  | live bound fits stack facts ok => exact walk_sound q w _ bound fits stack facts ok edge
  | done => contradiction

def link (q : Context) (w : World) : Ground.Link (Edge w.mode) (BIR.Generic.Wide q.code) where
  rel := Related q w
  rank := fun _ _ => 0
  next rel edge := by
    obtain ⟨_,seg,r⟩ := match_edge rel edge
    obtain ⟨_,path⟩ := seg.path
    exact ⟨_,_,path,r,fun h => nomatch h⟩

theorem forward (rel : Related q w a j) (path : Ground.Path (Edge w.mode) a n b) :
    ∃ m u, Ground.Path (BIR.Generic.Wide q.code) j m u ∧ Related q w b u := by
  obtain ⟨m,u,path,r,_⟩ := Ground.track (link q w) rel path
  exact ⟨m,u,path,r⟩

theorem termination (rel : Related q w a j) (path : Ground.Path (Edge w.mode) a n (.stop o)) :
    Ground.Eventually (Ground.must (BIR.Generic.Wide q.code)) (Post q w o) j := by
  let ev := Ground.Eventually (Ground.must (BIR.Generic.Wide q.code)) (Post q w o)
  suffices ∀ {b m}, Ground.Path (Edge w.mode) a m b → (∀ u, Related q w b u → ev u) → ev j by
    apply this path
    intro u r
    cases r with | done h => exact .done _ h
  intro b m p
  induction p with
  | nil => exact fun last => last _ rel
  | more _ e ih =>
    intro last
    apply ih
    intro u r
    obtain ⟨_,seg,next⟩ := match_edge r e
    exact seg.total (last _ next)

-- A stop can never occur partway through the segment that realizes
-- a source step. The reverse implication needs only source definedness:
-- it makes no assumption about termination, BIR steps or their results.
def Defined (mode : BIR.Mode) (a : State) :=
  ∀ {n fn x hs cs t}, Ground.Path (Edge mode) a n (.run fn x hs cs t) →
    ∃ b, Edge mode (.run fn x hs cs t) b

theorem cover {i : BIR.Generic.Config} (rel : Related q w a i) (live : Defined w.mode a)
    (path : Ground.Path (BIR.Generic.Wide q.code) i n j) :
    ∃ k b, Ground.Path (Edge w.mode) a k b ∧ (Related q w b j ∨ After q w b j) := by
  induction path with
  | nil => exact ⟨_,_,.nil,.inl rel⟩
  | @more _ before after _ e ih =>
    have tail : ∀ b, After q w b before → Related q w b after ∨ After q w b after := by
      rintro b ⟨_,seg,r⟩
      cases seg with
      | one hop => rw [hop.unique e]; exact .inl r
      | more hop rest => rw [hop.unique e]; exact .inr ⟨_,rest,r⟩
    obtain ⟨k,b,p,h⟩ := ih
    rcases h with r|seg
    · cases b with
      | run =>
        obtain ⟨_,edge⟩ := live p
        exact ⟨_,_,.more p edge,tail _ (match_edge r edge)⟩
      | stop =>
        cases r with
        | done h =>
          obtain ⟨_,_,rfl,_⟩ := h
          exact False.elim (Scalar.stopped e)
    · exact ⟨_,_,p,tail _ seg⟩

theorem every_stop {i : BIR.Generic.Config} (rel : Related q w a i) (live : Defined w.mode a)
    (path : Ground.Path (BIR.Generic.Wide q.code) i n (.stop st e,u)) :
    ∃ k o, Ground.Path (Edge w.mode) a k (.stop o) ∧ Post q w o (.stop st e,u) := by
  obtain ⟨_,_,p,h⟩ := cover rel live path
  rcases h with r|⟨_,seg,_⟩
  · cases r with | done h => exact ⟨_,_,p,h⟩
  · cases seg with
    | one hop | more hop _ => exact False.elim (Scalar.stopped hop.edge)

end Oath.Source.Aggregate
