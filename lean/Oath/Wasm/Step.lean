import Oath.Wasm.Execute

/- Typed small steps. Check the continuation before an arithmetic reply
   is chosen. Every allowed payload must work with that same continuation.
   The bounded runner takes canonical replies and prefers successful growth. -/
namespace Oath.Wasm
open BIR.Generic (FP)
set_option backward.match.sparseCases false

-- Look at the original stack, before the plan has popped the operands.
-- Use the decoded effect to distinguish a unary operation above other
-- live words from a binary operation. Conversions use the input format.
def scalarInput (v : Val) (x : Nat) : Bool :=
  match v with
  | .f32 => canonicalInput .f32 x
  | .f64 => canonicalInput .f64 x
  | _ => true

def requirements (op : Instr) (xs : Stack) (f : FP) : Requirements :=
  match op with
  | .numeric k => fun _ =>
    match Numeric.effect k,xs with
    | some ⟨[v],_⟩,a::_ => scalarInput v a.bits
    | some ⟨[_,_],_⟩,b::a::_ => canonicalPair f a.bits b.bits
    | _,_ => true
  | .simd k arg => fun i =>
    match V128.effect k arg,xs with
    | some ⟨[_],_⟩,a::_ =>
      let src : FP := if k = 0x5e then .f64 else if k = 0x5f then .f32 else f
      canonicalInput src (laneBits src.width a.bits i)
    | some ⟨[_,_],_⟩,b::a::_ =>
      canonicalPair f (laneBits f.width a.bits i) (laneBits f.width b.bits i)
    | _,_ => true
  | _ => fun _ => true

def Control.requirements : Control → FP → Requirements
  | .run ⟨_,op::_,_,xs,_⟩ _ => Oath.Wasm.requirements op xs
  | _ => fun _ _ => true

namespace Plan

def canonical : Plan → State
  | .tick s => s
  | .produce c _ t x => c.push (word t x)
  | .growth yes _ => yes

inductive Resume (rules : FP → Requirements) : Plan → State → Prop where
  | tick : Resume rules (.tick s) s
  | produced : Admits f t x y (rules f) → Resume rules (.produce c f t x) (c.push (word t y))
  | success : Resume rules (.growth yes no) yes
  | failure : Resume rules (.growth yes no) no

-- A symbolic continuation can cover every quiet reply. The actual
-- steps below always instantiate Resume with the operand requirements.
abbrev Next := Resume (fun _ _ => false)

def fits (out : Types) (s : State) := decide (s.out = out) && s.typed

def ready (out : Types) : Plan → Bool
  | .tick s => fits out s
  | .produce c _ t x =>
    (decide (c.out = out) && (c.store.typesOK && (!c.store.poisoned &&
      Frame.callers c.store.module c.out [t] (c.frame::c.callers)))) && x < 2^t.width
  | .growth yes no => fits out yes && fits out no

variable {p : Plan} {s : State} {out : Types} {rules : FP → Requirements}

theorem Resume.covered (h : Resume rules p s) : p.Next s := by
  cases h with
  | tick => exact .tick
  | success => exact .success
  | failure => exact .failure
  | produced a => exact .produced ⟨a.1,fun i hi => (chosen_lane a hi).produced⟩

theorem canonical_next (ok : p.ready out = true) : Resume rules p p.canonical := by
  cases p with
  | tick => exact .tick
  | growth => exact .success
  | produce =>
    exact .produced ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2,fun _ _ => .inl rfl⟩

theorem resume_typed (ok : p.ready out = true) (next : Resume rules p s) :
    s.out = out ∧ s.typed = true := by
  have fits' : fits out s = true := by
    cases next with
    | tick => exact ok
    | produced => exact (Bool.and_eq_true_iff.mp ok).1
    | success => exact (Bool.and_eq_true_iff.mp ok).1
    | failure => exact (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp fits'
  exact ⟨of_decide_eq_true eq,h⟩

theorem alternatives {a b : State} (ha : Resume rules p a) (hb : Resume rules p b) :
    a = b ∨ (∃ yes no, p = .growth yes no ∧
      ((a = yes ∧ b = no) ∨ (a = no ∧ b = yes))) ∨
    ∃ c f t x u v, p = .produce c f t x ∧
      Admits f t x u (rules f) ∧ Admits f t x v (rules f) ∧
      a = c.push (word t u) ∧ b = c.push (word t v) := by
  cases ha with
  | tick => cases hb; exact .inl rfl
  | success =>
    cases hb with
    | success => exact .inl rfl
    | failure => exact .inr (.inl ⟨_,_,rfl,.inl ⟨rfl,rfl⟩⟩)
  | failure =>
    cases hb with
    | failure => exact .inl rfl
    | success => exact .inr (.inl ⟨_,_,rfl,.inr ⟨rfl,rfl⟩⟩)
  | produced hu =>
    cases hb with
    | produced hv => exact .inr (.inr ⟨_,_,_,_,_,_,rfl,hu,hv,rfl,rfl⟩)

end Plan

def issue (s : State) : Option Plan :=
  if s.typed then (dispatch s).filter (Plan.ready s.out) else none

def Step (s t : State) : Prop := ∃ p, issue s = some p ∧ Plan.Resume s.control.requirements p t

-- Erasing the stack checks leaves the same instruction dispatch with
-- all arithmetic and allocation outcomes. Neither relation consumes fuel.
def RawStep (s t : State) : Prop := ∃ p, dispatch s = some p ∧ Plan.Resume s.control.requirements p t

variable {s t u : State} {p : Plan}

theorem issued (ok : issue s = some p) :
    s.typed = true ∧ dispatch s = some p ∧ p.ready s.out = true := by
  unfold issue at ok
  split at ok
  · next valid => exact ⟨valid,Option.filter_eq_some_iff.mp ok⟩
  · contradiction

theorem preservation (h : Step s t) : s.typed = true ∧ t.out = s.out ∧ t.typed = true := by
  obtain ⟨_,ok,next⟩ := h
  exact ⟨(issued ok).1,Plan.resume_typed (issued ok).2.2 next⟩

theorem invalid_stack (bad : s.typed = false) : ¬Step s t :=
  fun h => Bool.false_ne_true (bad.symm.trans (preservation h).1)

theorem returned_types (h : Step s t) {vs : Stack} (done : t.control = .returned vs) :
    types vs = s.out ∧ t.store.poisoned = false := by
  obtain ⟨_,out,valid⟩ := preservation h
  unfold State.typed at valid
  rw [done] at valid
  obtain ⟨health,typed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).2
  rw [Bool.not_eq_true'] at health
  exact ⟨(of_decide_eq_true typed).trans out,health⟩

theorem step_sound (h : Step s t) (k : Step s u) :
    t = u ∨ (∃ a b, dispatch s = some (.growth a b) ∧
      ((t = a ∧ u = b) ∨ (t = b ∧ u = a))) ∨
    ∃ c f ty x y z, dispatch s = some (.produce c f ty x) ∧
      Admits f ty x y (s.control.requirements f) ∧ Admits f ty x z (s.control.requirements f) ∧
      t = c.push (word ty y) ∧ u = c.push (word ty z) := by
  obtain ⟨p,ok,ht⟩ := h
  obtain ⟨q,ok',hu⟩ := k
  cases Option.some.inj (ok.symm.trans ok')
  rw [(issued ok).2.1]
  rcases Plan.alternatives ht hu with eq|⟨a,b,rfl,alt⟩|⟨c,f,ty,x,y,z,rfl,alt⟩
  · exact .inl eq
  · exact .inr (.inl ⟨a,b,rfl,alt⟩)
  · exact .inr (.inr ⟨c,f,ty,x,y,z,rfl,alt⟩)

theorem produce_iff {c : Cursor} {f : FP} {ty : Val} {x : Nat}
    (ok : issue s = some (.produce c f ty x)) :
    Step s t ↔ ∃ y, Admits f ty x y (s.control.requirements f) ∧ t = c.push (word ty y) := by
  constructor
  · rintro ⟨p,eq,next⟩
    cases Option.some.inj (eq.symm.trans ok)
    cases next with
    | produced h => exact ⟨_,h,rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨_,ok,.produced h⟩

theorem growth_iff {a b : State} (ok : issue s = some (.growth a b)) :
    Step s t ↔ t = a ∨ t = b := by
  constructor
  · rintro ⟨p,eq,next⟩
    cases Option.some.inj (eq.symm.trans ok)
    cases next
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨_,ok,.success⟩
    · exact ⟨_,ok,.failure⟩

-- Executable witnesses for noncanonical paths. Payloads are checked
-- against the actual arithmetic result, independently for each lane.
inductive Answer where
  | usual
  | payload (bits : Nat)
  | denyGrowth

def permits (f : FP) (t : Val) (x y : Nat) (strict : Requirements) : Bool :=
  y < 2^t.width && (List.range (t.width/f.width)).all fun i =>
    let a := laneBits f.width x i
    let b := laneBits f.width y i
    decide (a = b ∨ (a = f.nan ∧ if strict i then
      (b < 2^f.width ∧ f.nan ≤ f.mag b) ∧ f.mag b = f.nan else b < 2^f.width ∧ f.nan ≤ f.mag b))

theorem permits_iff {f : FP} {ty : Val} {x y : Nat} :
    permits f ty x y strict = true ↔ Admits f ty x y strict := by
  rw [permits,Bool.and_eq_true_iff,List.all_eq_true]
  unfold Admits ResultLane BIR.Generic.Quiet
  exact ⟨fun h => ⟨of_decide_eq_true h.1,fun i hi =>
    of_decide_eq_true (h.2 i (List.mem_range.mpr hi))⟩,
    fun h => ⟨decide_eq_true h.1,fun i hi => decide_eq_true (h.2 i (List.mem_range.mp hi))⟩⟩

def Plan.answer (input : Control) : Plan → Answer → Option State
  | p,.usual => some p.canonical
  | .produce c f ty x,.payload y =>
    if permits f ty x y (input.requirements f) then some (c.push (word ty y)) else none
  | .growth _ no,.denyGrowth => some no
  | _,_ => none

theorem answer_step {a : Answer} (ok : issue s = some p) (h : p.answer s.control a = some t) : Step s t := by
  refine ⟨p,ok,?_⟩
  cases a with
  | usual => cases h; exact Plan.canonical_next (issued ok).2.2
  | denyGrowth => cases p <;> cases h; exact .failure
  | payload y =>
    cases p with
    | produce =>
      rw [Plan.answer] at h
      split at h
      · next valid => cases h; exact .produced (permits_iff.mp valid)
      · contradiction
    | _ => contradiction

def drive : List Answer → State → Option State
  | [],s => some s
  | a::as,s => do drive as (← (← issue s).answer s.control a)

theorem drive_path {answers : List Answer} (ok : drive answers s = some t) :
    ∃ n, Ground.Path Step s n t := by
  induction answers generalizing s with
  | nil => cases ok; exact ⟨0,.nil⟩
  | cons a rest ih =>
    rw [drive] at ok
    obtain ⟨p,request,after⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,reply,done⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨n,path⟩ := ih done
    exact ⟨1+n,Ground.join (.more .nil (answer_step request reply)) path⟩

theorem poisoned_terminal (bad : s.store.poisoned = true) : ¬Step s t := by
  rintro ⟨p,ok,_⟩
  have h := (issued ok).2.1
  unfold dispatch at h
  rw [ite_eq_left bad] at h
  contradiction

theorem trap_final (h : Step s t) {why : Fault} (trapped : t.control = .trapped why) :
    t.store.poisoned = true ∧ (∀ u, ¬Step t u) ∧ ∀ key args, t.reuse key args = none := by
  have good := (preservation h).2.2
  unfold State.typed at good
  rw [trapped] at good
  have bad : t.store.poisoned = true := (Bool.and_eq_true_iff.mp good).2
  refine ⟨bad,fun _ => poisoned_terminal bad,?_⟩
  intro key args
  unfold State.reuse
  rw [trapped]

def link : Ground.Link Step RawStep where
  rel a b := a = b ∧ a.typed = true
  rank _ _ := 0
  next := by
    rintro a b i ⟨rfl,_⟩ h
    obtain ⟨p,ok,next⟩ := h
    exact ⟨1,b,.more .nil ⟨p,(issued ok).2.1,next⟩,
      ⟨rfl,(Plan.resume_typed (issued ok).2.2 next).2⟩,fun eq => nomatch eq⟩

theorem path_typed {n : Nat} (ok : s.typed = true) (path : Ground.Path Step s n t) :
    t.typed = true ∧ ∃ k, Ground.Path RawStep s k t := by
  obtain ⟨k,j,trace,⟨rfl,valid⟩,_⟩ := Ground.track link (s := s) ⟨rfl,ok⟩ path
  exact ⟨valid,k,trace⟩

def State.stopped (s : State) : Bool :=
  match s.control with | .run .. => false | _ => true

def run : Nat → State → Option State
  | 0,s => if s.stopped then some s else none
  | fuel+1,s => if s.stopped then some s else (issue s).bind fun p => run fuel p.canonical

theorem run_path {fuel : Nat} (ok : run fuel s = some t) :
    t.stopped = true ∧ ∃ n, Ground.Path Step s n t := by
  induction fuel generalizing s with
  | zero =>
    rw [run] at ok
    split at ok
    · next done => cases ok; exact ⟨done,0,.nil⟩
    · contradiction
  | succ fuel ih =>
    rw [run] at ok
    split at ok
    · next done => cases ok; exact ⟨done,0,.nil⟩
    · obtain ⟨p,issuedPlan,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨done,n,path⟩ := ih rest
      have step : Step s p.canonical := ⟨p,issuedPlan,Plan.canonical_next (issued issuedPlan).2.2⟩
      exact ⟨done,1+n,Ground.join (.more .nil step) path⟩

theorem execution {input key : Bytes} {args : Stack} {answers : List Answer} {fuel : Nat}
    (init : start input key args = some s) (prefixRun : drive answers s = some t)
    (finish : run fuel t = some u) :
    u.stopped = true ∧ u.typed = true ∧ u.out = s.out ∧
      (∃ n, Ground.Path Step s n u) ∧ ∃ k, Ground.Path RawStep s k u := by
  obtain ⟨i,p⟩ := drive_path prefixRun
  obtain ⟨stop,j,q⟩ := run_path finish
  have path := Ground.join p q
  obtain ⟨typed,raw⟩ := path_typed (start_typed init).1 path
  have result : ∀ {n v}, Ground.Path Step s n v → v.out = s.out := by
    intro n v trace
    induction trace with
    | nil => rfl
    | more _ step ih => exact (preservation step).2.1.trans ih
  exact ⟨stop,typed,result path,⟨i+j,path⟩,raw⟩

end Oath.Wasm
