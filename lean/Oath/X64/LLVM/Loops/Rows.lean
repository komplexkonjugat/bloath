import Oath.X64.LLVM.Loops.Region

namespace Oath.X64.LLVM.Loops
open Oath.BIR (Loc Mode Bounds)
open Oath.BIR.Generic
set_option backward.match.sparseCases false

structure Row where
  facts : Facts
  events : List Event
  fresh : Nat
  next : Node Store

structure Cursor where
  facts : Facts
  events : List Event
  fresh : Nat
  store : Store

def Cursor.row (c : Cursor) (t : Node Store) := Row.mk c.facts c.events c.fresh t
def Cursor.edge (c : Cursor) (x : Expr) (b : Bool) (t : Node Store) :=
  {(c.row t) with facts := condition (norm x) b :: c.facts}

def Represents (id : Nat) (mode : Mode) (ρ : Inputs) (h : Heap) (j : Config) : Node Store → Prop
  | .run s => ∃ u, j = source id mode s u ∧ Models ρ h u s
  | .stop a => Source.sees mode j (a.eval ρ)

def Ends (id : Nat) (mode : Mode) (ρ : Inputs) (initial : Heap) (row : Row) (j : Config) :=
  ∃ h, TrueAt row.facts ρ ∧ Trace ρ initial row.events h ∧ Represents id mode ρ h j row.next

def Issued (p : Code) (id : Nat) (s : Store) (i : Instruction) :=
  fetch p ⟨id,s.block,s.pc⟩ = some i

def advance (p : Code) : Config → Option Config
  | (.run s,w) =>
    match (dispatch p (.run s,w) : Packets.Op (.run s)) with
    | .tick j m => some (j,{w with memory := m})
    | _ => none
  | _ => none

def Pulse (p : Code) (i j : Config) := Wide p i j ∧ advance p i = some j

def Correct (c : Cursor) (a : Action) (rs : List Row) :=
  ∀ {p id mode ρ init h u i}, Issued p id c.store i → i.action = a →
    TrueAt c.facts ρ → Trace ρ init c.events h → Models ρ h u c.store →
    ∃ r ∈ rs, ∃ σ j, Same c.fresh ρ σ ∧ c.fresh ≤ r.fresh ∧
      Pulse p (source id mode c.store u) j ∧ Ends id mode σ init r j

abbrev Rows (c : Cursor) (a : Action) := {rs : List Row // Correct c a rs}

variable {p : Code} {id : Nat} {s : Store} {ρ : Inputs} {mode : Mode}
  {h init : Heap} {u : Values} {i : Instruction} {c : Cursor}

theorem tick (hit : Issued p id s i)
    (step : execute p mode (state id s u) .empty i = .tick next mem) :
    Pulse p (source id mode s u) (next,⟨mem,[],mode⟩) := by
  have eq : dispatch p (source id mode s u) = Packets.Op.tick (s := state id s u) next mem := by
    change fetch p (point (state id s u)) = some i at hit
    change dispatch p (.run (state id s u),⟨.empty,[],mode⟩) = _
    rw [dispatch,hit]
    exact step
  refine ⟨.canonical ?_,?_⟩
  · unfold BIR.Generic.Step
    rw [eq]
    exact ⟨(),rfl⟩
  · unfold source at eq ⊢
    rw [advance,eq]; rfl

theorem running (hit : Issued p id c.store i) (env : TrueAt c.facts ρ)
    (tr : Trace ρ init c.events h)
    (step : execute p mode (state id c.store u) .empty i = .tick (.run (state id t v)) .empty)
    (ok : Models ρ h v t) :
    ∃ σ j, Same c.fresh ρ σ ∧ c.fresh ≤ (c.row (.run t)).fresh ∧
      Pulse p (source id mode c.store u) j ∧ Ends id mode σ init (c.row (.run t)) j :=
  ⟨ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,tick hit step,h,env,tr,v,rfl,ok⟩

theorem Models.goto (r : Models ρ h u s) (j) : Models ρ h u (s.goto j) :=
  ⟨r.reg,r.mem,r.words⟩

def paths (c : Cursor) (x : Expr) (y n : Node Store) :=
  match select c.facts x with
  | some true => [c.edge x true y]
  | some false => [c.edge x false n]
  | none => [c.edge x true y,c.edge x false n]

theorem taken (env : TrueAt c.facts ρ) (x : Expr) (y n : Node Store)
    (test : decide (x.eval ρ = 1) = b) :
    c.edge x b (if b then y else n) ∈ paths c x y n ∧
    TrueAt (condition (norm x) b :: c.facts) ρ := by
  refine ⟨?_,env.cons ((cond_iff ..).mpr test)⟩
  unfold paths
  split
  · next eq => cases test.symm.trans (selected eq env); exact List.mem_cons_self
  · next eq => cases test.symm.trans (selected eq env); exact List.mem_cons_self
  · cases b <;> simp

def simple (c : Cursor) (a : Action) (s : Store)
    (step : ∀ {p id mode ρ h u i}, i.action = a → Models ρ h u c.store →
      ∃ v, execute p mode (state id c.store u) .empty i = .tick (.run (state id s v)) .empty ∧
        Models ρ h v s) : Rows c a :=
  ⟨[c.row (.run s)],by
    intro p id mode ρ init h u i hit act env tr ok
    obtain ⟨v,e,r⟩ := step (p := p) (id := id) (mode := mode) act ok
    exact ⟨_,List.mem_cons_self,running hit env tr e r⟩⟩

def literal (c : Cursor) (d v : Nat) : Option (Rows c (.literal d v)) :=
  if ok : ¬c.store.live (.reg d) then some
    (simple c _ (c.store.write (.reg d) (.lit v)) (by
      intro p id mode ρ h u i act r
      refine ⟨_,?_,r.write _ ok (fun _ _ => by contradiction)⟩
      rw [execute,act]; rfl))
  else none

def copy (c : Cursor) (d j : Loc) (take : Bool) : Option (Rows c (.copy d j take)) := do
  let k := if take then some j else none
  if live : c.store.live j then
    if safe : take = false then
      return simple c _ (c.store.bulk d c.store.area) (by
        intro p id mode ρ h u i act r
        have get := r.mem live.1
        rw [live.2] at get
        refine ⟨_,?_,r.bulk r.reg _⟩
        rw [execute,act]
        simp only [state,get,safe,Bool.false_eq_true,ite_false]; rfl)
    else none
  else
    match eq : c.store.get j with
    | none => none
    | some v =>
    if ok : ¬c.store.live d ∧ (c.store.area ≠ .empty → some c.store.loc ≠ k) then
      return simple c _ (c.store.write d v k) (by
        intro p id mode ρ h u i act r
        refine ⟨_,?_,r.write v ok.1 ok.2⟩
        rw [execute,act]; simp only [state,r.get eq]; rfl)
    else none

def binary (c : Cursor) (d : Nat) (t : Integer) (k x y : Nat) :
    Option (Rows c (.binary d t k x y)) := do
  match hx : c.store.read t.bits x,hy : c.store.read t.bits y with
  | some a,some b =>
    match eq : Source.bin t k a b with
    | none => none
    | some v =>
      if ok : ¬c.store.live (.reg d) then
        return simple c _ (c.store.write (.reg d) (norm v)) (by
          intro p id mode ρ h u i act r
          obtain ⟨xv,xs,_⟩ := r.read hx id
          obtain ⟨yv,ys,_⟩ := r.read hy id
          refine ⟨_,?_,r.write _ ok (fun _ _ => by contradiction)⟩
          rw [execute,act]; simp only [xv,yv,bind,Option.bind,Source.bin_ok eq xs ys,norm_eval]; rfl)
      else none
  | _,_ => none

def castRow (c : Cursor) (d : Nat) (t z : Integer) (x : Nat) :
    Option (Rows c (.cast d t z x)) :=
  match hx : c.store.read t.bits x with
  | none => none
  | some a =>
    if ok : ¬c.store.live (.reg d) ∧ t.signed = false then some
      (simple c _ (c.store.write (.reg d) (norm (.cut z.bits a))) (by
        intro p id mode ρ h u i act r
        refine ⟨_,?_,r.write _ ok.1 (fun _ _ => by contradiction)⟩
        rw [execute,act]
        simp only [(r.read hx id).2.2,Integer.value,ok.2,Bool.false_and,Bool.false_eq_true,
          ite_false,Integer.encode_nat,norm_eval,Expr.eval]
        rfl))
    else none

def branch (c : Cursor) (x y n : Nat) : Option (Rows c (.branch x y n)) :=
  match hx : c.store.read 1 x with
  | none => none
  | some a =>
    let yes := c.store.goto y
    let no := c.store.goto n
    some ⟨paths c a (.run yes) (.run no),by
      intro p id mode ρ init h u i hit act env tr r
      obtain ⟨get,small,_⟩ := r.read hx id
      by_cases good : a.eval ρ = 1
      · obtain ⟨mem,fs⟩ := taken env a (.run yes) (.run no) (decide_eq_true good)
        refine ⟨_,mem,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,
          tick (mode := mode) (u := u) hit (next := .run (state id yes u)) (mem := .empty) ?_,
          h,fs,tr,u,rfl,r.goto _⟩
        rw [execute,act]; simp only [get,ite_eq_left good]; rfl
      · have zero := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
          (Nat.le_of_lt_succ (show a.eval ρ < 2 from small)) good))
        obtain ⟨mem,fs⟩ := taken env a (.run yes) (.run no) (decide_eq_false good)
        refine ⟨_,mem,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,
          tick (mode := mode) (u := u) hit (next := .run (state id no u)) (mem := .empty) ?_,
          h,fs,tr,u,rfl,r.goto _⟩
        rw [execute,act]; simp only [get,ite_eq_right good,ite_eq_left zero]; rfl⟩

def ret (c : Cursor) (x : Nat) : Option (Rows c (.ret x)) :=
  match hx : c.store.get (.reg x) with
  | none => none
  | some a =>
    some ⟨[c.row (.stop (.value a))],by
      intro p id mode ρ init h u i hit act env tr r
      have step : execute p mode (state id c.store u) .empty i =
          finish (state id c.store u) .empty (.returned (.word (a.eval ρ))) := by
        rw [execute,act]; simp only [state,r.get hx]
      exact ⟨_,List.mem_cons_self,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,tick hit step,h,env,tr,rfl⟩⟩

def trap (c : Cursor) (k : Nat) : Rows c (.trap k) :=
  ⟨[c.row (.stop (.fault k))],by
    intro p id mode ρ init h u i hit act env tr r
    have step : execute p mode (state id c.store u) .empty i =
        finish (state id c.store u) .empty (terminalExit p mode (state id c.store u) k i.origin) := by
      rw [execute,act]
    refine ⟨_,List.mem_cons_self,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,tick hit step,h,env,tr,?_⟩
    by_cases tag : k = 4
    · subst k; cases mode <;> exact ⟨rfl,by first | rfl | exact .inl rfl⟩
    · rw [terminalExit,ite_eq_right tag]; exact ⟨rfl,.inr tag⟩⟩

end Oath.X64.LLVM.Loops
