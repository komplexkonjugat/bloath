import Oath.Wasm.Complete.Typing

/- A register-only suffix cannot see its store. Transport the scalar and
   SIMD proof to the actual wrapper instance, including *all* arithmetic
   replies. The active frame still names its real final definition. -/
namespace Oath.Wasm.Structural.Complete.Registers
open Ground (Eventually must Path)
set_option backward.match.sparseCases false

def register : Instr → Bool
  | .localGet _ | .localSet _ | .int64 _ | .numeric _ | .saturating _ | .select none
  | .ret | .finish => true
  | _ => false

structure Bound (a b : Instance) (f : Definition) : Prop where
  left : a.typesOK
  right : b.typesOK
  live : a.poisoned = false
  fresh : b.poisoned = false
  defn : (a.module.definition f.index == some f) = (b.module.definition f.index == some f)

def frame (f : Definition) (xs : List Instr) (ls : Locals) (vs : Stack) : Frame :=
  ⟨f,xs,ls,vs,[]⟩

def cur (a : Instance) (f : Definition) (xs : List Instr) (ls : Locals) (vs : Stack) : Cursor :=
  ⟨a,result,frame f xs ls vs,[]⟩

inductive Pair (a b : Instance) (f : Definition) : State → State → Prop where
  | live {xs ls vs} : xs.all register →
      Pair a b f (cur a f xs ls vs).state (cur b f xs ls vs).state
  | stop {vs} : Pair a b f ⟨a,result,.returned vs⟩ ⟨b,result,.returned vs⟩
  | fail : Pair a b f ⟨{a with poisoned := true},result,.trapped .arithmetic⟩
      ⟨{b with poisoned := true},result,.trapped .arithmetic⟩

inductive Plans (a b : Instance) (f : Definition) : Option Plan → Option Plan → Prop where
  | none : Plans a b f none none
  | tick : Pair a b f s t → Plans a b f (some (.tick s)) (some (.tick t))
  | reply {xs ls vs fmt ty x} : xs.all register →
      Plans a b f (some (.produce (cur a f xs ls vs) fmt ty x))
        (some (.produce (cur b f xs ls vs) fmt ty x))

variable {a b : Instance} {f : Definition} {s t u : State} {xs : List Instr} {op : Instr}
  {ls : Locals} {vs : Stack} {c : Validation.Context} {m n : Module}
  {p q : Option Plan}

theorem check_same (reg : xs.all register) :
    Validation.check m f.sig f.body c xs = Validation.check n f.sig f.body c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons op xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp reg
    cases xs with
    | nil => rfl
    | cons x xs =>
      have eq : c.advance m f.sig f.body op = c.advance n f.sig f.body op := by
        cases op <;> try contradiction
        case select arg => cases arg <;> first | rfl | contradiction
        all_goals rfl
      change (c.advance m _ _ op).any (fun d => Validation.check m _ _ d (x::xs)) =
        (c.advance n _ _ op).any (fun d => Validation.check n _ _ d (x::xs))
      rw [eq]
      cases c.advance n f.sig f.body op with
      | none => rfl
      | some d => exact ih rest

theorem callers (h : Bound a b f) (reg : xs.all register) (pending : Types) :
    Frame.callers a.module result pending [frame f xs ls vs] =
      Frame.callers b.module result pending [frame f xs ls vs] := by
  simp only [Frame.callers,Frame.typed,frame,Frame.regions,h.defn]
  rw [check_same (m := a.module) (n := b.module) (f := f) reg]

theorem Pair.typed (h : Bound a b f) (same : Pair a b f s t) : s.typed = t.typed := by
  cases same with
  | live reg =>
    simp only [State.typed,Cursor.state,cur,h.left,h.right,h.live,h.fresh,callers h reg]
  | stop => simp only [State.typed,h.left,h.right,h.live,h.fresh]
  | fail =>
    change (a.typesOK && true) = (b.typesOK && true)
    rw [h.left,h.right]

theorem Plans.bind {α : Type} {x : Option α} {y : Option α} {r k : α → Option Plan}
    (eq : x = y) (next : ∀ i, x = some i → Plans a b f (r i) (k i)) :
    Plans a b f (x >>= r) (y >>= k) := by
  subst y
  cases x with
  | none => exact .none
  | some i => exact next i rfl

theorem emits (reg : xs.all register) (e : Effect) (ys : Stack) :
    Plans a b f ((cur a f xs ls vs).emit e ys) ((cur b f xs ls vs).emit e ys) := by
  unfold Cursor.emit
  exact .bind rfl (fun _ _ => .tick (.live reg))

theorem calculates (reg : xs.all register) (e : Effect) (ys : Stack) (v : Calculation) :
    Plans a b f ((cur a f xs ls vs).calculate e ys v) ((cur b f xs ls vs).calculate e ys v) := by
  unfold Cursor.calculate
  cases e.push with
  | nil => exact .none
  | cons t ts =>
    cases ts with
    | cons => exact .none
    | nil =>
      cases v with
      | exact => exact emits reg _ _
      | arithmetic => exact .reply reg
      | trap => exact .tick .fail

theorem perform (reg : xs.all register) (one : register op)
    (normal : ¬(op matches .ret | .finish | .select _)) :
    Plans a b f ((cur a f xs ls vs).perform op) ((cur b f xs ls vs).perform op) := by
  delta Cursor.perform
  dsimp only
  refine Plans.bind ?_ ?_
  · cases op <;> first | contradiction | rfl
  intro e _
  refine Plans.bind rfl ?_
  rintro ⟨args,rest⟩ _
  cases op <;> try contradiction
  case localGet i =>
    cases args with
    | nil => exact .bind rfl (fun _ _ => emits reg _ _)
    | cons => exact .none
  case localSet i =>
    match args with
    | [v] =>
      refine Plans.bind rfl ?_
      intro dest write
      obtain ⟨_,eq⟩ := guarded write
      cases eq
      exact emits reg _ _
    | [] | _::_::_ => exact .none
  case numeric k =>
    match args with
    | [v] | [v,_] => exact calculates reg _ _ _
    | [] | _::_::_::_ => exact .none
  case saturating k =>
    match args with
    | [v] => exact calculates reg _ _ _
    | [] | _::_::_ => exact .none
  case int64 z =>
    cases args with
    | nil => exact emits reg _ _
    | cons => exact .none

theorem leaves (explicit : Bool) :
    Plans a b f ((cur a f xs ls vs).leave explicit) ((cur b f xs ls vs).leave explicit) := by
  unfold Cursor.leave
  refine Plans.bind rfl ?_
  rintro ⟨args,rest⟩ _
  exact .bind rfl (fun _ _ => .tick .stop)

theorem selects (reg : xs.all register) :
    Plans a b f ((cur a f xs ls vs).select none) ((cur b f xs ls vs).select none) := by
  match vs with
  | [] => exact .none
  | v::rest =>
    have h (s : Instance) : (cur s f xs ls (v::rest)).condition =
        if v.ty == .i32 then some (v.bits,cur s f xs ls rest) else none := by
      change (do guard (v.ty == Val.i32); pure (v.bits,cur s f xs ls rest) : Option (Nat × Cursor)) = _
      unfold guard; split <;> rfl
    rw [Cursor.select,Cursor.select,h,h]
    split
    · rw [Option.bind_eq_bind,Option.bind_some,Option.bind_some]
      match rest with
      | _::_::_ => exact .bind rfl (fun _ _ => .tick (.live reg))
      | [] | [_] => exact .none
    · exact .none

theorem Pair.dispatches (h : Bound a b f) (same : Pair a b f s t) :
    Plans a b f (dispatch s) (dispatch t) := by
  cases same with
  | stop =>
    rw [dispatch,dispatch]; dsimp only; rw [h.live,h.fresh]; exact .none
  | fail => exact .none
  | @live ops ls vs reg =>
    rw [dispatch,dispatch,ite_eq_right (show ¬(cur a f ops ls vs).state.store.poisoned = true from
      Bool.eq_false_iff.mp h.live),ite_eq_right (show ¬(cur b f ops ls vs).state.store.poisoned = true from
      Bool.eq_false_iff.mp h.fresh)]
    cases ops with
    | nil => exact .none
    | cons op xs =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp reg
      change Plans a b f ((cur a f xs ls vs).execute op) ((cur b f xs ls vs).execute op)
      cases op <;> try contradiction
      case select arg => cases arg <;> first | contradiction | exact selects rest
      case ret => exact leaves true
      case finish =>
        change Plans a b f ((cur a f xs ls vs).finish) ((cur b f xs ls vs).finish)
        unfold Cursor.finish
        exact .bind rfl (fun _ _ => leaves false)
      all_goals exact perform rest one (by nofun)

theorem Pair.issues (h : Bound a b f) (same : Pair a b f s t) :
    Plans a b f (issue s) (issue t) := by
  have out : s.out = result ∧ t.out = result := by cases same <;> exact ⟨rfl,rfl⟩
  rw [issue,issue,out.1,out.2,same.typed h]
  split
  · have related := same.dispatches h
    generalize dispatch s = x, dispatch t = y at related ⊢
    cases related with
    | none => exact .none
    | @tick l r eq =>
      have o : l.out = result ∧ r.out = result := by cases eq <;> exact ⟨rfl,rfl⟩
      have e : (Plan.tick l).ready result = (Plan.tick r).ready result := by
        rw [Plan.ready,Plan.ready,Plan.fits,Plan.fits,o.1,o.2,eq.typed h]
      simp only [Option.filter,e]
      split <;> first | exact .none | exact .tick eq
    | @reply ops ls vs fmt ty x reg =>
      have e : (Plan.produce (cur a f ops ls vs) fmt ty x).ready result =
          (Plan.produce (cur b f ops ls vs) fmt ty x).ready result := by
        simp only [Plan.ready,cur,h.left,h.right,h.live,h.fresh,callers h reg]
      simp only [Option.filter,e]
      split <;> first | exact .none | exact .reply reg
  · exact .none

theorem Pair.step (h : Bound a b f) (same : Pair a b f s t) (go : Step s u) :
    ∃ v, Step t v ∧ Pair a b f u v := by
  have plans := same.issues h
  obtain ⟨p,hit,next⟩ := go
  have inputs : s.control = t.control := by cases same <;> rfl
  rw [inputs] at next
  rw [hit] at plans
  generalize eq : issue t = dst at plans
  cases plans with
  | tick pair => cases next; exact ⟨_,⟨_,eq,.tick⟩,pair⟩
  | reply reg =>
    cases next with
    | produced choice => exact ⟨_,⟨_,eq,.produced choice⟩,.live reg⟩

theorem Pair.all {goal dest : State → Prop} (h : Bound a b f)
    (done : ∀ x y, Pair a b f x y → goal x → dest y)
    (run : Eventually (must Step) goal s) (same : Pair a b f s t) :
    Eventually (must Step) dest t := by
  induction run generalizing t with
  | done x hit => exact .done _ (done _ _ same hit)
  | step x _ move _ ih =>
    obtain ⟨_,first⟩ := move.1
    obtain ⟨_,live,_⟩ := same.step h first
    refine .step _ (Step t) ⟨⟨_,live⟩,fun _ e => e⟩ ?_
    intro v hv
    have rev : Pair b a f t x := by cases same <;> constructor; assumption
    obtain ⟨u,go,pair⟩ := rev.step ⟨h.right,h.left,h.fresh,h.live,h.defn.symm⟩ hv
    exact ih _ (move.2 _ go) (by cases pair <;> constructor; assumption)

theorem Pair.path {k : Nat} (h : Bound a b f) (same : Pair a b f s t) (go : Path Step s k u) :
    ∃ v, Path Step t k v ∧ Pair a b f u v := by
  induction go with
  | nil => exact ⟨_,.nil,same⟩
  | more _ step ih =>
    obtain ⟨_,path,atStep⟩ := ih
    obtain ⟨_,move,pair⟩ := atStep.step h step
    exact ⟨_,.more path move,pair⟩

def answer (a : Instance) (x : Nat) : State := ⟨a,result,.returned [raw x]⟩

theorem Pair.returns {x : Nat} (pair : Pair a b f s t) (eq : s = answer a x) :
    t = answer b x := by
  have ret := congrArg State.control eq
  cases pair <;> cases ret; rfl

theorem transport {pred : Nat → Prop} (h : Bound a b f) (same : Pair a b f s t)
    (go : Float.Covers s pred (answer a)) : Float.Covers t pred (answer b) := by
  constructor
  · intro goal k
    have run := go.all (fun v => ∀ y, Pair a b f v y → Eventually (must Step) goal y)
      (fun x hx => .done _ (by intro y eq; rw [eq.returns rfl]; exact k x hx))
    have total := Pair.all (dest := fun y => Eventually (must Step) goal y) h
      (fun _ _ eq ok => ok _ eq) run same
    clear same go
    induction total with
    | done _ hit => exact hit
    | step _ _ move _ ih => exact .step _ _ move ih
  · intro x hx
    obtain ⟨_,go⟩ := go.each x hx
    obtain ⟨_,path,pair⟩ := same.path h go
    exact ⟨_,pair.returns rfl ▸ path⟩

end Oath.Wasm.Structural.Complete.Registers
