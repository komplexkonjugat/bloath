import Oath.Wasm.LLVM.Optimized.Calls

/- Derive the frame condition from the same operand split and dispatch as
   Step. Even a store that happens to leave a byte unchanged must fall in
   the reservation or take its place in the public retirement sequence. -/
namespace Oath.Wasm.LLVM.Optimized
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def Protected (w : Window) (p : Spec) (events : List Event) (s t : Instance) :=
  ∀ j, (j < w.low ∨ w.top ≤ j) →
    (events.filterMap Event.public = [] ∨ j < p.base ∨ p.base+20 ≤ j) →
    (t.memory.bind (·.read j)) = (s.memory.bind (·.read j))

namespace Protected
variable {w : Window} {p : Spec} {es : List Event} {c : Cursor} {t : State}
  {e : Effect} {written : Option (Nat × Nat)} {m : Memory} {n a : Nat}

theorem same {s u : Instance} (eq : u.memory = s.memory) : Protected w p es s u := by
  intro j _ _
  rw [eq]

theorem emit {xs : Stack} (h : c.emit e xs = some (.tick t)) : t.store.memory = c.store.memory := by
  obtain ⟨_,_,_,_,_,eq⟩ := Cursor.emit_preserves h
  cases eq; rfl

theorem commit {data : Fin n → Octet} (mem : c.store.memory = some m)
    (h : c.commit e (m.replace a n data) written = some (.tick t))
    (legal : w.owns c a n ∨ (es.filterMap Event.public ≠ [] ∧ p.base ≤ a ∧ a+n ≤ p.base+20)) :
    Protected w p es c.store t.store := by
  unfold Cursor.commit at h
  cases change : m.replace a n data with
  | none => rw [change] at h; cases h; exact same rfl
  | some next =>
    rw [change] at h
    have bytes : t.store.memory = some next := emit h
    intro j outside clean
    rw [bytes,mem]
    apply Memory.replace_outside change
    rintro ⟨lo,hi⟩
    rcases legal with live|⟨reported,low,top⟩
    · obtain ⟨_,_,ok⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp live).2
      obtain ⟨_,low,base,top⟩ := of_decide_eq_true ok
      rcases outside with l|r
      · exact Nat.not_lt_of_ge (Nat.le_trans low (Nat.le_trans base lo)) l
      · exact Nat.not_lt_of_ge (Nat.le_trans top r) hi
    · rcases clean with no|l|r
      · exact reported no
      · exact Nat.not_lt_of_ge (Nat.le_trans low lo) l
      · exact Nat.not_lt_of_ge (Nat.le_trans top r) hi

theorem bulk {op : Instr} (kind : op = .memoryCopy ∨ op = .memoryFill)
    (ev : inspectOp w p c op = some es) (h : c.perform op = some (.tick t)) :
    Protected w p es c.store t.store := by
  obtain ⟨e,eff,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨args,xs⟩,pop,h⟩ := Option.bind_eq_some_iff.mp h
  rcases kind with rfl|rfl <;>
    delta inspectOp at ev <;>
    dsimp only at ev <;>
    rw [bind_at eff,bind_at pop] at ev <;>
    change memoryEvents _ _ _ _ args = some es at ev <;>
    cases args with
    | nil => contradiction
    | cons n args =>
      cases args with
      | nil => contradiction
      | cons v args =>
        cases args with
        | nil => contradiction
        | cons d args =>
          cases args with
          | cons => contradiction
          | nil =>
            delta memoryEvents at ev
            dsimp only at ev
            split at ev
            · next ok =>
              obtain ⟨m,mem,run⟩ := Option.bind_eq_some_iff.mp h
              first
              | exact commit mem run (.inl ok)
              | change c.commit e (m.copy d.bits v.bits n.bits) = _ at run
                unfold Memory.copy at run
                split at run
                · exact commit mem run (.inl ok.1)
                · cases run; exact same rfl
            · contradiction

theorem access {k : Nat} {arg : MemArg} (ev : inspectOp w p c (.access k arg) = some es)
    (h : c.perform (.access k arg) = some (.tick t)) : Protected w p es c.store t.store := by
  obtain ⟨e,eff,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨args,xs⟩,pop,h⟩ := Option.bind_eq_some_iff.mp h
  delta inspectOp at ev
  dsimp only at ev
  rw [bind_at eff,bind_at pop] at ev
  change memoryEvents _ _ _ _ args = some es at ev
  obtain ⟨m,mem,run⟩ := Option.bind_eq_some_iff.mp h
  change c.access e m k arg args = _ at run
  match args with
  | [base] =>
    delta memoryEvents at ev
    dsimp only at ev
    split at ev
    · next live =>
      delta Cursor.access at run
      rw [ite_eq_left live.1] at run
      cases load : m.load (base.bits+arg.offset) (2^scalarAlign k) with
      | none => simp only [load] at run; cases run; exact same rfl
      | some v =>
        simp only [load] at run
        exact same (emit run)
    · contradiction
  | [v,base] =>
    delta memoryEvents at ev
    dsimp only at ev
    by_cases load : k < 0x36
    · simp [load] at ev
    delta Cursor.access at run
    rw [ite_eq_right load] at run
    apply commit mem run
    simp only [load,ite_false] at ev
    split at ev
    · exact .inl (by assumption)
    · split at ev
      · next report =>
        cases ev
        obtain ⟨rfl,_,lo,hi⟩ := report
        exact .inr ⟨(fun h => nomatch h),lo,hi⟩
      · contradiction
  | [] | _::_::_::_ => contradiction

theorem calculation {v : Calculation} {xs : Stack}
    (h : c.calculate e xs v = some (.tick t)) : t.store.memory = c.store.memory := by
  unfold Cursor.calculate at h
  match eq : e.push with
  | [_] =>
    rw [eq] at h
    cases v with
    | exact => exact emit h
    | arithmetic => cases h
    | trap => cases h; rfl
  | [] | _::_::_ => rw [eq] at h; contradiction

def basic : Instr → Bool
  | .nop | .call _ | .localGet _ | .localSet _ | .localTee _ | .globalGet _ | .globalSet _
  | .int32 _ | .int64 _ | .numeric _ => true
  | _ => false

theorem basic_memory {op : Instr} (ok : basic op) (step : c.perform op = some (.tick t)) :
    t.store.memory = c.store.memory := by
  obtain ⟨e,_,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨⟨args,xs⟩,_,run⟩ := Option.bind_eq_some_iff.mp step
  cases op with
  | call =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp run
    cases eq; rfl
  | numeric =>
    match args with
    | [_] | [_,_] => exact calculation run
    | [] | _::_::_::_ => contradiction
  | globalSet =>
    match args with
    | [v] =>
      obtain ⟨_,set,out⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,set⟩ := Option.bind_eq_some_iff.mp set
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp set
      cases eq
      have result := emit out
      exact result
    | [] | _::_::_ => contradiction
  | localSet | localTee =>
    match args with
    | [_] =>
      obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp run
      have result := emit out
      exact result
    | [] | _::_::_ => contradiction
  | nop | localGet | globalGet | int32 | int64 =>
    cases args with
    | nil =>
      first
      | exact emit run
      | obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp run
        exact emit out
    | cons => contradiction
  | _ => contradiction

theorem enter {ty : BlockType} {loop take : Bool} (h : c.enter ty loop take = some (.tick t)) :
    t.store.memory = c.store.memory := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq; rfl

theorem leave {explicit : Bool} (h : c.leave explicit = some (.tick t)) :
    t.store.memory = c.store.memory := by
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
  cases fs : c.callers <;> rw [fs] at eq <;> cases eq <;> rfl

theorem branch {i : Nat} (h : c.branch i = some (.tick t)) : t.store.memory = c.store.memory := by
  unfold Cursor.branch at h
  split at h
  · exact leave h
  · cases hit : c.frame.labels.drop i with
    | nil => rw [hit] at h; contradiction
    | cons l ls =>
      rw [hit] at h
      obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at eq
      cases r : l.restart with
      | none => rw [r] at eq; cases eq; rfl
      | some a => cases a; rw [r] at eq; cases eq; rfl

theorem condition {k : Cursor} (h : c.condition = some (n,k)) : k.store = c.store := by
  unfold Cursor.condition at h
  cases stack : c.frame.stack with
  | nil => rw [stack] at h; contradiction
  | cons =>
    rw [stack] at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq; rfl

theorem execute {op : Instr} (ev : inspectOp w p c op = some es)
    (h : c.execute op = some (.tick t)) : Protected w p es c.store t.store := by
  cases op with
  | access => exact access ev h
  | memoryFill => exact bulk (.inr rfl) ev h
  | memoryCopy => exact bulk (.inl rfl) ev h
  | block | loop => exact same (enter h)
  | ret => exact same (leave h)
  | br => exact same (branch h)
  | finish =>
    obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp h
    cases labels : c.frame.labels with
    | nil => rw [labels] at run; exact same (leave run)
    | cons =>
      rw [labels] at run
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq; exact same rfl
  | branchIf | brIf | select =>
    obtain ⟨⟨n,k⟩,cond,run⟩ := Option.bind_eq_some_iff.mp h
    have eq := condition cond
    apply same
    rw [← eq]
    dsimp only at run
    first
    | exact enter run
    | split at run
      · cases run; rfl
      · exact branch run
    | match stack : k.frame.stack with
      | _::_::_ =>
        rw [stack] at run
        obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp run
        cases result; rfl
      | [] | [_] => rw [stack] at run; contradiction
  | unreachable => cases h; exact same rfl
  | drop =>
    delta Cursor.execute at h
    cases stack : c.frame.stack <;> rw [stack] at h
    · contradiction
    · cases h; exact same rfl
  | nop | call | localGet | localSet | localTee | globalGet | globalSet | int32 | int64 | numeric =>
    exact same (basic_memory (op := _) (by rfl) h)
  | _ => contradiction

theorem tick {s : State} (ev : observe w p s = some es) (h : issue s = some (.tick t)) :
    Protected w p es s.store t.store := by
  have hit := (issued h).2.1
  unfold dispatch at hit
  split at hit
  · contradiction
  unfold observe at ev
  cases ctl : s.control with
  | run f fs =>
    cases code : f.code with
    | nil => simp only [ctl,code] at hit; contradiction
    | cons op ops =>
      simp only [ctl,code] at hit ev
      exact execute (c := ⟨s.store,s.out,{f with code := ops},fs⟩) ev hit
  | _ => rw [ctl] at hit; contradiction

end Protected

theorem Runs.frame (r : Runs w p x es y) : Protected w p es x.state.store y.state.store := by
  induction r with
  | stop => exact Protected.same rfl
  | tick ev hit _ ih =>
    intro j other clean
    rw [List.filterMap_append,List.append_eq_nil_iff] at clean
    exact (ih j other (clean.imp_left And.right)).trans
      (Protected.tick ev hit j other (clean.imp_left And.left))

end Oath.Wasm.LLVM.Optimized
