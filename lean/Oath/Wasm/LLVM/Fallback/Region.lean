import Oath.Wasm.Complete.Sound

/- A register trace can also be the straight-line part of a loop.
   Check it in an empty region, then splice it at a boundary with
   empty operand stack. The frame, outer labels, continuation and RAM
   are the real ones at each step of the resulting execution. -/
namespace Oath.Wasm.Structural.Complete.Region
open Ground (Eventually must)
open Linear (Ram Context Seq)
set_option backward.match.sparseCases false

def localOp : Instr → Bool
  | .localGet _ | .localSet _ | .int64 _ | .numeric _ | .saturating _ | .select none => true
  | _ => false

def isolated (c : Site) : Site :=
  ⟨shadow c.m,c.fn,[⟨[],[.unreachable,.finish],[],none⟩]⟩

def clean (c : Site) (s : Seq) :=
  (Linear.ops s).all localOp && Linear.ready (isolated c) [.finish] s

variable {c : Site} {ls : Locals} {r : Ram} {rest xs : List Instr} {vs : Stack}
  {op : Instr} {ts : Types} {s : Seq} {a b : State}

open Validation in
theorem splice {m m' : Module} {f : Definition} {st : Shape} {j k : List Types} {out : Types}
    (ops : xs.all localOp) (live : st.dead = false)
    (check : Validation.check m f.sig f.body ⟨st,[],j,[]⟩ (xs ++ [.finish]))
    (last : Validation.check m' f.sig f.body ⟨Validation.live [],out,k,[]⟩ rest) :
    Validation.check m' f.sig f.body ⟨st,out,k,[]⟩ (xs ++ rest) := by
  induction xs generalizing st with
  | nil =>
    obtain ⟨slots,dead⟩ := st
    change dead = false at live
    subst dead
    cases slots
    · exact last
    · contradiction
  | cons op xs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ops
    have nonempty : rest ≠ [] := by rintro rfl; contradiction
    have split (t : List Instr) (h : t ≠ []) (l : Module) (ctx : Validation.Context) :
        Validation.check l f.sig f.body ctx (op::t) =
          (ctx.advance l f.sig f.body op).any (fun d => Validation.check l f.sig f.body d t) := by
      cases t <;> first | contradiction | rfl
    rw [List.cons_append,split _ (by simp)] at check
    rw [List.cons_append,split _ (by simp [nonempty])]
    obtain ⟨d,h,tail⟩ := any_some check
    let advance (u : Shape) : Option Shape := do
      if op = .select none then u.select
      else
        let e ← effect m f.sig f.body op
        return (← u.consume e.pop).push e.push
    have same (l : Module) (goal : Types) (jumps : List Types) :
        (Validation.Context.mk st goal jumps []).advance l f.sig f.body op =
          (advance st).map (fun sh => ⟨sh,goal,jumps,[]⟩) := by
      cases op <;> try contradiction
      case select ty => cases ty <;> first | contradiction | simp [advance,Validation.Context.advance,Option.map_eq_bind,Function.comp_def]
      all_goals simp [advance,Validation.Context.advance,Option.map_eq_bind,Function.comp_def,Option.bind_assoc] <;> rfl
    rw [same] at h ⊢
    obtain ⟨u,done,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [done,Option.map_some]
    apply ih more _ tail
    unfold advance at done
    have consume {v w : Shape} {t : Types} (e : v.consume t = some w) : w.dead = v.dead := by
      induction t generalizing v with
      | nil => cases e; rfl
      | cons x t ih =>
        rw [Shape.consume] at e
        obtain ⟨⟨_,q⟩,pop,more⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨_,more⟩ := guarded more
        rw [ih more]
        cases v with
        | mk stack dead =>
          cases stack <;> cases dead <;> cases pop <;> rfl
    split at done
    · rw [Shape.select] at done
      obtain ⟨v,e,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨⟨_,w⟩,a,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨⟨_,z⟩,b,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨_,done⟩ := guarded done
      rw [← Option.some.inj done]
      have h := (consume e).trans live
      obtain ⟨stack,dead⟩ := v
      change dead = false at h
      subst dead
      cases stack with
      | nil => contradiction
      | cons head more =>
        cases a
        cases more <;> cases b; rfl
    · obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨_,e,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      exact (consume e).trans live

theorem ready (ops : xs.all localOp) (last : c.ready rest [])
    (check : (isolated c).ready (xs ++ [.finish]) ts) : c.ready (xs ++ rest) ts := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1
  obtain ⟨m,f,labs⟩ := c
  cases labs with
  | nil => exact splice (f := f) ops rfl h last
  | cons l labs =>
    obtain ⟨⟨endOK,restart⟩,after⟩ := Bool.and_eq_true_iff.mp last |>.imp_left Bool.and_eq_true_iff.mp
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨splice (f := f) ops rfl h endOK,restart⟩,after⟩

structure SiteOK (c : Site) (r : Ram) (rest : List Instr) : Prop where
  healthy : (r.install c.m).typesOK
  actual : c.m.definition c.fn.index == some c.fn
  last : c.ready rest []

def before (c : Site) (xs : List Instr) (ls : Locals) (vs : Stack) :=
  Float.cursor (isolated c) ls (xs ++ [.finish]) vs
def after (c : Site) (r : Ram) (rest xs : List Instr) (ls : Locals) (vs : Stack) : Cursor :=
  ⟨r.install c.m,result,c.frame ls (xs ++ rest) vs,[]⟩

theorem callers (ok : SiteOK c r rest) (ops : xs.all localOp)
    (check : Frame.callers (isolated c).m result ts [(before c xs ls vs).frame]) :
    Frame.callers c.m result ts [(after c r rest xs ls vs).frame] := by
  simp only [Frame.callers,Frame.typed,before,after,Float.cursor,Site.frame,Bool.and_eq_true_iff] at check ⊢
  exact ⟨⟨⟨⟨ok.actual,check.1.1.1.2⟩,check.1.1.2⟩,ready ops ok.last check.1.2⟩,check.2⟩

theorem typed (ok : SiteOK c r rest) (ops : xs.all localOp) (h : (before c xs ls vs).state.typed) :
    (after c r rest xs ls vs).state.typed :=
  Bool.and_eq_true_iff.mpr ⟨ok.healthy,Bool.and_eq_true_iff.mpr ⟨rfl,callers ok ops
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2⟩⟩

inductive Moves (c : Site) (r : Ram) (rest xs : List Instr) : Option Plan → Option Plan → Prop where
  | none : Moves c r rest xs none none
  | trap : Moves c r rest xs
      (some (.tick ⟨{store (isolated c).m with poisoned := true},result,.trapped .arithmetic⟩))
      (some (.tick ⟨{r.install c.m with poisoned := true},result,.trapped .arithmetic⟩))
  | tick {l v} : Moves c r rest xs (some (.tick (before c xs l v).state))
      (some (.tick (after c r rest xs l v).state))
  | reply {l v f t z} : Moves c r rest xs (some (.produce (before c xs l v) f t z))
      (some (.produce (after c r rest xs l v) f t z))

theorem Moves.bind {α : Type} {x y : Option α} {f g : α → Option Plan} (eq : x = y)
    (next : ∀ i, x = some i → Moves c r rest xs (f i) (g i)) :
    Moves c r rest xs (x >>= f) (y >>= g) := by
  subst y
  cases x with
  | none => exact .none
  | some i => exact next i rfl

theorem emits (e : Effect) (ys : Stack) :
    Moves c r rest xs ((before c xs ls vs).emit e ys) ((after c r rest xs ls vs).emit e ys) := by
  unfold Cursor.emit
  exact .bind rfl (fun _ _ => .tick)

theorem calculates (e : Effect) (ys : Stack) (v : Calculation) :
    Moves c r rest xs ((before c xs ls vs).calculate e ys v)
      ((after c r rest xs ls vs).calculate e ys v) := by
  unfold Cursor.calculate
  cases e.push with
  | nil => exact .none
  | cons t ts =>
    cases ts with
    | cons => exact .none
    | nil =>
      cases v with
      | exact => exact emits _ _
      | arithmetic => exact .reply
      | trap => exact .trap

theorem move (one : localOp op) : Moves c r rest xs
    (dispatch (before c (op::xs) ls vs).state) (dispatch (after c r rest (op::xs) ls vs).state) := by
  change Moves c r rest xs ((before c xs ls vs).execute op) ((after c r rest xs ls vs).execute op)
  by_cases sel : op = .select none
  · subst op
    change Moves _ _ _ _ ((before _ _ _ _).select none) ((after _ _ _ _ _ _).select none)
    cases vs with
    | nil => exact .none
    | cons v tail =>
      have h (u : Cursor) : (u.stack (v::tail)).condition =
          if v.ty == .i32 then some (v.bits,u.stack tail) else none := by
        change (do guard (v.ty == Val.i32); pure (v.bits,u.stack tail) : Option (Nat × Cursor)) = _
        unfold guard; split <;> rfl
      rw [Cursor.select,Cursor.select]
      change Moves _ _ _ _ (((before c xs ls []).stack (v::tail)).condition >>= _)
        (((after c r rest xs ls []).stack (v::tail)).condition >>= _)
      rw [h,h]
      split
      · match tail with
        | _::_::_ => exact Moves.bind (x := guard _) rfl (fun _ _ => .tick)
        | [] | [_] => exact .none
      · exact .none
  have e (u : Cursor) : u.execute op = u.perform op := by
    cases op <;> try contradiction
    case select t => cases t <;> contradiction
    all_goals rfl
  rw [e,e]
  delta Cursor.perform
  dsimp only
  refine Moves.bind ?_ ?_
  · cases op <;> try contradiction
    case select t => cases t <;> contradiction
    all_goals rfl
  intro eff effectEq
  refine Moves.bind rfl ?_
  rintro ⟨args,ys⟩ _
  clear effectEq
  cases op <;> try contradiction
  case select t => cases t <;> contradiction
  case localGet i =>
    cases args with
    | nil => exact .bind rfl (fun _ _ => emits _ _)
    | cons => exact .none
  case localSet i =>
    match args with
    | [v] =>
      by_cases good : (localType c.fn.sig c.fn.body i == some v.ty) = true
      · simp [Frame.set,before,after,Float.cursor,Site.frame,isolated,guard,good]
        exact emits (c := c) (ls := (i,v)::ls.filter (fun p => p.1 != i)) (vs := vs) _ _
      · simp [Frame.set,before,after,Float.cursor,Site.frame,isolated,guard,good]; exact .none
    | [] | _::_::_ => exact .none
  case numeric k =>
    match args with
    | [v] | [v,_] => exact calculates _ _ _
    | [] | _::_::_::_ => exact .none
  case saturating k =>
    match args with
    | [v] => exact calculates _ _ _
    | [] | _::_::_ => exact .none
  case int64 z =>
    cases args with
    | nil => exact emits _ _
    | cons => exact .none

def Stop (c : Site) (p : Locals → Prop) (s : State) :=
  ∃ l, p l ∧ s = (before c [] l []).state

theorem dead {p : Locals → Prop} (run : Eventually (must Step) (Stop c p) a)
    (poison : a.store.poisoned) : False := by
  cases run with
  | done _ h => obtain ⟨_,_,rfl⟩ := h; contradiction
  | step _ _ h _ =>
    obtain ⟨_,_,hit,_⟩ := h.1
    have bad := (issued hit).2.1
    rw [dispatch,poison] at bad
    contradiction

theorem boundary {p : Locals → Prop}
    (run : Eventually (must Step) (Stop c p) (before c [] ls vs).state) :
    p ls ∧ vs = [] := by
  cases run with
  | done _ h =>
    obtain ⟨l,ok,eq⟩ := h
    obtain ⟨same,empty⟩ : ls = l ∧ vs = [] := by
      simp only [before,Float.cursor,Cursor.state,Site.frame,State.mk.injEq,Control.run.injEq,
        Frame.mk.injEq,true_and,and_true] at eq
      exact eq
    exact ⟨same.symm ▸ ok,empty⟩
  | step _ _ h cont =>
    obtain ⟨u,edge⟩ := h.1
    have more := cont _ (h.2 _ edge)
    obtain ⟨q,hit,next⟩ := edge
    have raw := (issued hit).2.1
    cases vs with
    | cons v vs =>
      have no : dispatch (before c [] ls (v::vs)).state = none := rfl
      rw [no] at raw; contradiction
    | nil =>
      change some (Plan.tick ((Site.mk (shadow c.m) c.fn []).atOps ls []
        [.unreachable,.finish] [])) = some q at raw
      cases raw; cases next
      cases more with
      | done _ h => obtain ⟨_,_,eq⟩ := h; cases eq
      | step _ _ h cont =>
        obtain ⟨u,edge⟩ := h.1
        have tail := cont _ (h.2 _ edge)
        obtain ⟨q,hit,next⟩ := edge
        have stop := (issued hit).2.1
        change some (Plan.tick ⟨{store (shadow c.m) with poisoned := true},result,
          .trapped .unreachable⟩) = some q at stop
        cases stop; cases next
        exact False.elim (dead tail rfl)

theorem transfer {p : Locals → Prop} {goal : State → Prop} (ok : SiteOK c r rest)
    (ops : xs.all localOp) (run : Eventually (must Step) (Stop c p) (before c xs ls vs).state)
    (last : ∀ l, p l → Eventually (must Step) goal (r.run c l [] rest [])) :
    Eventually (must Step) goal (after c r rest xs ls vs).state := by
  induction xs generalizing ls vs with
  | nil =>
    obtain ⟨done,rfl⟩ := boundary run
    exact last _ done
  | cons op xs ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ops
    cases run with
    | done _ h =>
      obtain ⟨_,_,eq⟩ := h
      have same := congrArg (fun s : State => match s.control with
        | .run f _ => f.code.length | _ => 0) eq
      change (op::(xs ++ [Instr.finish])).length = 1 at same
      rw [List.length_cons,List.length_append,List.length_singleton] at same
      exact False.elim (Nat.noConfusion (Nat.succ.inj same))
    | step _ _ h cont =>
      obtain ⟨_,q,hit,next⟩ := h.1
      obtain ⟨pre,raw,ready⟩ := issued hit
      have actual := typed ok ops pre
      have both := move (c := c) (r := r) (rest := rest) (xs := xs) (ls := ls) (vs := vs) one
      rw [raw] at both
      generalize eq : dispatch (after c r rest (op::xs) ls vs).state = dst at both
      cases both with
      | trap =>
        cases next
        exact False.elim (dead (cont _ (h.2 _ ⟨_,hit,.tick⟩)) rfl)
      | @tick l v =>
        have tick := issuing actual (typed (ls := l) (vs := v) ok more ready) rfl eq
        refine .step _ (Step _) ⟨⟨_,_,tick,.tick⟩,fun _ e => e⟩ ?_
        intro t e
        cases (tick_exact tick t).mp e
        exact ih more (cont _ (h.2 _ ⟨_,hit,.tick⟩))
      | @reply l v f t z =>
        have valid : (Plan.produce (after c r rest xs l v) f t z).ready result := by
          obtain ⟨hd,small⟩ := Bool.and_eq_true_iff.mp ready
          exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
            ⟨ok.healthy,Bool.and_eq_true_iff.mpr ⟨rfl,callers ok more
             (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).2).2).2⟩⟩⟩,small⟩
        have send : issue (after c r rest (op::xs) ls vs).state =
            some (.produce (after c r rest xs l v) f t z) := by
          rw [issue,ite_eq_left actual]; exact Option.filter_eq_some_iff.mpr ⟨eq,valid⟩
        refine .step _ (Step _) ⟨⟨_,_,send,Plan.canonical_next valid⟩,fun _ e => e⟩ ?_
        rintro u ⟨_,off,e⟩
        cases Option.some.inj (send.symm.trans off)
        cases e with
        | produced choice => exact ih more (cont _ (h.2 _ ⟨_,hit,.produced choice⟩))

theorem run {α : Type} {p : α → Prop} {dst : α → Locals} {goal : State → Prop}
    (env : Context c r ls []) (types : (store (isolated c).m).typesOK)
    (defn : (isolated c).m.definition c.fn.index == some c.fn)
    (check : clean c s) (endOK : c.ready rest [])
    (work : Float.Runs (isolated c) ls [] s p dst (fun _ => []))
    (done : ∀ i, p i → Context c r (dst i) [] →
      Eventually (must Step) goal (r.run c (dst i) [] rest [])) :
    Eventually (must Step) goal (r.run c ls [] (Linear.ops s ++ rest) []) := by
  have e : Env (isolated c) ls [] := ⟨types,defn,env.bindings,env.params,env.callers⟩
  obtain ⟨ops,ready⟩ := Bool.and_eq_true_iff.mp check
  have sig : c.fn.sig.effect.push = result := beq_iff_eq.mp (show (c.fn.sig.effect.push == result) from env.callers)
  have finish : (isolated c).ready [.finish] [] := by
    simp only [isolated,Site.ready,Frame.regions,sig]; rfl
  obtain ⟨_,exec⟩ := work.run e ready (fun _ _ => finish)
  let post := fun l => ∃ a, p a ∧ l = dst a
  have term := exec.all (Stop c post) (fun i h => .done _ ⟨_,⟨_,h,rfl⟩,rfl⟩)
  refine transfer (ls := ls) (vs := []) ⟨env.healthy,env.fn,endOK⟩ ops term ?_
  rintro _ ⟨i,h,rfl⟩
  have later := work.env e i h
  exact done i h ⟨env.healthy,env.global,env.fn,later.bindings,later.params,env.callers⟩

end Oath.Wasm.Structural.Complete.Region
