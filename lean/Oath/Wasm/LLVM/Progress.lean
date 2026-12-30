import Oath.Wasm.LLVM.Source
import Oath.Ground.Total

/- The clock and log are observers; neither restricts Wasm.Step. Keep the
   four-store windows because release cleanup can issue further stores
   between recording the trap and executing unreachable. -/
namespace Oath.Wasm.LLVM
open BIR.Generic (Config Wide Code)
open Ground (Path Eventually must)
set_option backward.match.sparseCases false

structure Log where
  windows : List (List (Nat × Nat)) := []
  wrote : Bool := false

def Log.note (l : Log) (op : Instr) (s : Instance) : Log :=
  ⟨s.stores::l.windows,l.wrote || match op with
    | .access k _ => decide (0x36 ≤ k)
    | _ => false⟩

def Log.observe (l : Log) (s : State) : Log :=
  match s.control with
  | .run f _ => match f.code with
    | op::_ => l.note op s.store
    | [] => l
  | _ => l

structure Trace where
  left : Nat
  log : Log
  state : State

def Trace.resume (x : Trace) (s : State) : Trace :=
  ⟨x.left-1,x.log.observe x.state,s⟩

def Trace.step (x y : Trace) := Step x.state y.state ∧ y = x.resume y.state

theorem Trace.lift {x : Trace} {n : Nat} {s : State} (h : Path Step x.state n s) :
    ∃ y, Path Trace.step x n y ∧ y.state = s := by
  induction h with
  | nil => exact ⟨_,.nil,rfl⟩
  | more _ step ih =>
    obtain ⟨u,path,rfl⟩ := ih
    exact ⟨u.resume _,.more path ⟨step,rfl⟩,rfl⟩

structure Spec where
  code : Code
  id : Nat
  physical : Nat
  base : Nat
  result : Val

def Spec.record (p : Spec) (kind : Nat) (o : BIR.Origin) : Record :=
  ⟨kind,o.getD 0xffffffff,p.physical⟩

-- Blood 0.0.27 retires the instance after storing the four public words.
-- The observer retains just the last four i32 stores at each step.
def retiredLog (base : Nat) (r : Record) :=
  (base+16,2)::(r.stores base).reverse.take 3

def recorded (x : Trace) (base : Nat) (r : Record) :=
  (r.stores base).reverse ∈ x.log.windows

def sealed (x : Trace) (base : Nat) (r : Record) :=
  x.state.store.poisoned = true ∧ x.state.control = .trapped .unreachable ∧
  r.kind < 9 ∧ 0 < r.fnId ∧ recorded x base r ∧
  x.state.store.stores = retiredLog base r ∧
  ∃ mem, x.state.store.memory = some mem ∧ mem.record base = some r.words ∧
    mem.load (base+16) 4 = some 2

theorem sealed_exact {x : Trace} {base : Nat} {r : Record} (h : sealed x base r) :
    externalCode r.kind = some (r.kind+1) ∧ 0 < r.fnId ∧ x.state.store.poisoned = true ∧
    x.state.control = .trapped .unreachable ∧ recorded x base r ∧
    (∃ m, x.state.store.memory = some m ∧
      m.record base = some [r.kind+1,r.origin,r.fnId,0] ∧ base+16 ≤ m.size) ∧
    (∀ t, ¬Step x.state t) ∧ ∀ name args, x.state.reuse name args = none := by
  obtain ⟨bad,trap,k,owner,stores,_,m,mem,bytes,_⟩ := h
  refine ⟨ite_eq_left k,owner,bad,trap,stores,⟨m,mem,bytes,?_⟩,fun _ => poisoned_terminal bad,?_⟩
  · obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp bytes
    obtain ⟨_,_,b⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨_,_,c⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨v,last,_⟩ := Option.bind_eq_some_iff.mp c
    exact Memory.load_bound (m := m) (addr := base+12) (n := 4) (x := v) last
  · intro name args; rw [State.reuse,trap]

def Spec.matches (p : Spec) (mode : BIR.Mode) (x : Trace) (i : Config) : Prop :=
  ∃ s exit, i = (.stop s exit,{mode,memory := BIR.Generic.Memory.empty.unwind}) ∧ s.id = p.id ∧
    ((∃ a, exit = .returned (.word a) ∧ a < 2^p.result.width ∧
       x.state.control = .returned [word p.result a] ∧ x.state.store.poisoned = false ∧
       x.log.wrote = false) ∨
     ∃ k o, exit = (if k = 4 ∧ mode = .contract then .denied else .trap k o) ∧
       sealed x p.base (p.record k o))

namespace GroundProgress

def Goal (p : Spec) (i : Config) (x : Trace) :=
  ∃ n j, Path (Wide p.code) i (n+1) j ∧ p.matches i.2.mode x j

inductive Cover (p : Spec) (i : Config) : Trace → Prop where
  | stop : x.state.stopped → Goal p i x → Cover p i x
  | step : 0 < x.left → x.state.stopped = false → (∃ u, Step x.state u) →
      (∀ u, Step x.state u → Cover p i (x.resume u)) → Cover p i x

theorem stopped {s u : State} (h : s.stopped) : ¬Step s u := by
  rintro ⟨_,ok,_⟩
  have hit := (issued ok).2.1
  cases e : s.control <;> simp [State.stopped,e,dispatch] at h hit

-- A scalar segment stutters only while its clock decreases. Its final
-- step commits the positive Wide path selected by this execution.
def link (p : Spec) (mode : BIR.Mode) : Ground.Link Trace.step (Wide p.code) where
  rel x i := (Cover p i x ∧ x.state.stopped = false ∧ i.2.mode = mode) ∨
    (x.state.stopped ∧ p.matches mode x i)
  rank x _ := x.left
  next := by
    rintro x y i (⟨c,live,same⟩|⟨done,_⟩) ⟨step,h⟩
    · cases c with
      | stop done => exact False.elim (Bool.false_ne_true (live.symm.trans done))
      | step pos _ _ next =>
        have later : Cover p i y := h.symm ▸ next _ step
        cases later with
        | stop done goal =>
          obtain ⟨n,j,path,g⟩ := goal
          rw [same] at g
          exact ⟨n+1,j,path,.inr ⟨done,g⟩,fun z => nomatch z⟩
        | step a b c d =>
          have eq := congrArg Trace.left h
          exact ⟨0,i,.nil,.inl ⟨.step a b c d,b,same⟩,fun _ =>
            Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Nat.sub_lt pos Nat.zero_lt_one)⟩
    · exact False.elim (stopped done step)

theorem agree {p : Spec} {i : Config} {x : Trace} {n : Nat} {u : State}
    (h : Cover p i x) (live : x.state.stopped = false) (path : Path Step x.state n u)
    (done : u.stopped) :
    ∃ y m j, Path Trace.step x n y ∧ y.state = u ∧ Path (Wide p.code) i m j ∧
      p.matches i.2.mode y j := by
  obtain ⟨y,trace,rfl⟩ := Trace.lift path
  obtain ⟨m,j,src,r,_⟩ := Ground.track (link p i.2.mode) (s := i) (.inl ⟨h,live,rfl⟩) trace
  rcases r with ⟨_,bad,_⟩|⟨_,ok⟩
  · exact False.elim (Bool.false_ne_true (bad.symm.trans done))
  · exact ⟨y,m,j,trace,rfl,src,ok⟩

theorem total {p : Spec} {i : Config} {x : Trace} (h : Cover p i x) :
    Eventually (must Step) (fun u => ∃ y, y.state = u ∧ Goal p i y) x.state := by
  induction h with
  | stop _ goal => exact .done _ ⟨_,rfl,goal⟩
  | step _ _ enabled _ ih => exact .step _ _ ⟨enabled,fun _ e => e⟩ ih

end GroundProgress
end Oath.Wasm.LLVM
