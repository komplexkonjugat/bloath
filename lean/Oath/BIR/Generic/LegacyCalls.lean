import Oath.BIR.Generic.Calls
import Oath.BIR.Generic.Legacy
import Oath.BIR.Slice

/- The old Report stack uses linked ids. The old Library stack instead
   stores the leaf id on the saved frame, then runs the leaf as program
   zero. State both encodings explicitly. Audit.lean checks these rules
   against the actual legacy functions, including their sparse matches. -/
namespace Oath.BIR.Generic.Legacy
set_option backward.match.sparseCases false

def datum : Value → Datum
  | .word n => .word n
  | .pair a b => .tuple [.word a,.word b]
  | .bytes n a => .owned 8 n a

def frame (f : Frame Value) : Frame Datum :=
  ⟨f.block,f.pc,fun x => (f.get x).map datum⟩

def saved (c : Saved Value) : Saved Datum := ⟨c.id,frame c.frame,c.dst⟩

def stack (s : BIR.State) : State := ⟨s.id,frame s.frame,s.saved.map saved⟩

theorem frame_write (f : Frame Value) (d : Nat) (v : Value) :
    frame (f.write (.reg d) v) = (frame f).write (.reg d) (datum v) := by
  unfold frame Frame.write
  congr 1
  funext x
  by_cases eq : x = .reg d <;> simp [eq]

def one (a : Nat) : Frame Value :=
  ⟨0,0,fun x => if x = .slot 0 then some (.word a) else none⟩

def two (a b : Nat) : Frame Value :=
  ⟨0,0,fun x => if x = .slot 0 then some (.word a) else if x = .slot 1 then some (.word b) else none⟩

def push (s : BIR.State) (d g a : Nat) : BIR.State :=
  ⟨g,one a,⟨s.id,s.frame,d⟩::s.saved⟩

def param (r slot width : Nat) : Binding := ⟨.reg r,[],slot,.leaf (.word width)⟩

abbrev ReadInstr := Program → Frame Value → Nat → Option Instr
abbrev ReportStep := Program → Mode → Nat → BIR.State → Move

structure CallRules (read : ReadInstr) (next : ReportStep) : Prop where
  call : ∀ p mode depth s d g r o a, read p s.frame s.id = some (.call d g r o) →
    s.frame.get (.reg r) = some (.word a) → next p mode depth s = .more (push s d g a)
  ret : ∀ p mode depth id f c rest r v, read p f id = some (.ret r) →
    f.get (.reg r) = some v → next p mode depth ⟨id,f,c::rest⟩ = .more (c.resume rest v)
  top : ∀ p mode depth id f r n, read p f id = some (.ret r) →
    f.get (.reg r) = some (.word n) → next p mode depth ⟨id,f,[]⟩ = .stop (.normal n)
  trap : ∀ p mode depth s k o, read p s.frame s.id = some (.trap k o) →
    next p mode depth s = .stop (terminal mode (depth+s.saved.length) k o)

variable {read : ReadInstr} {next : ReportStep} {old : BIR.State} {f : Frame Value} {id : Nat}

theorem report_call (rules : CallRules read next) (op : read p old.frame old.id = some (.call d g r o))
    (arg : old.frame.get (.reg r) = some (.word a)) (small : a < 2^width)
    (mode : Mode) (depth : Nat) (code : Code) (m : Memory) (result : Nat) (bytes : List Nat) :
    next p mode depth old = .more (push old d g a) ∧
      execute code mode (stack old) m {action := .direct d result g [param r 0 width] bytes,origin := o} =
        .tick (.run (stack (push old d g a))) m.enter := by
  refine ⟨rules.call _ _ _ _ _ _ _ _ _ op arg,?_⟩
  have bind : bindArgs (stack old) [param r 0 width] = some (frame (one a)).get := by
    have accept : Input.accepts (.leaf (.word width)) (.word a) := decide_eq_true small
    simp [bindArgs,projectField,stack,frame,param,arg,datum,Datum.readPath,accept,one,guard]
    rfl
  simp only [execute,bind]
  rfl

theorem report_resume (rules : CallRules read next) (op : read p f id = some (.ret r))
    (result : f.get (.reg r) = some v) (mode : Mode) (depth : Nat) (code : Code) (m : Memory)
    (c : Saved Value) (rest : List (Saved Value)) :
    let s : BIR.State := ⟨id,f,c::rest⟩
    next p mode depth s = .more (c.resume rest v) ∧
      execute code mode (stack s) m {action := .ret r} =
        .tick (.run (stack (c.resume rest v))) m.leave := by
  refine ⟨rules.ret _ _ _ _ _ _ _ _ _ op result,?_⟩
  have live : (frame f).get (.reg r) = some (datum v) := by simp [frame,result]
  simp only [execute,stack,List.map_cons,live,saved,Saved.resume,frame_write]

theorem report_return (rules : CallRules read next) (op : read p f id = some (.ret r))
    (result : f.get (.reg r) = some (.word n)) (mode : Mode) (depth : Nat) (code : Code) (m : Memory) :
    let s : BIR.State := ⟨id,f,[]⟩
    next p mode depth s = .stop (.normal n) ∧
      execute code mode (stack s) m {action := .ret r} = finish (stack s) m (.returned (.word n)) := by
  refine ⟨rules.top _ _ _ _ _ _ _ op result,?_⟩
  simp [execute,stack,frame,result,datum]

theorem report_entry (rules : CallRules read next) (op : read p f id = some (.trap .requiresClause o))
    (mode : Mode) (code : Code) (m : Memory) :
    let s : BIR.State := ⟨id,f,[]⟩
    next p mode 0 s = .stop (if mode = .contract then .denied else .trap .requiresClause o) ∧
      execute code mode (stack s) m {action := .trap 4,origin := o} =
        finish (stack s) m (if mode = .contract then .denied else .trap 4 o) := by
  intro s
  rw [rules.trap p mode 0 s _ _ op]
  cases mode <;> exact ⟨rfl,rfl⟩

-- Report records the failing terminator's origin. The generic trap
-- additionally resolves the suspended caller and attributes requires to
-- its call site. In both machines this is a trap at every positive depth.
theorem report_requires (rules : CallRules read next) (op : read p f id = some (.trap .requiresClause o))
    {c : Saved Value} (site : fetch code ⟨c.id,c.frame.block,c.frame.pc⟩ = some call)
    (rest : List (Saved Value)) (mode : Mode) (depth : Nat) (m : Memory) :
    let s : BIR.State := ⟨id,f,c::rest⟩
    next p mode depth s = .stop (.trap .requiresClause o) ∧
      execute code mode (stack s) m {action := .trap 4,origin := o} =
        finish (stack s) m (.trap 4 call.origin (some c.id)) := by
  intro s
  rw [rules.trap p mode depth s _ _ op]
  constructor
  · simp [terminal,s]
  · simp [execute,terminalExit,blame,stack,s,saved,frame,site]

theorem report_trap (rules : CallRules read next) (op : read p old.frame old.id = some (.trap k o))
    (other : k ≠ .requiresClause) (mode : Mode) (depth : Nat) (code : Code) (m : Memory) :
    next p mode depth old = .stop (.trap k o) ∧
      execute code mode (stack old) m {action := .trap (tag k),origin := o} =
        finish (stack old) m (.trap (tag k) o) := by
  rw [rules.trap _ _ _ _ _ _ op]
  have ne : tag k ≠ 4 := by cases k <;> first | contradiction | decide
  simp [terminal,other,execute,terminalExit,ne]

abbrev LibraryStep := Slice.Image → Slice.Views → BIR.State → Move

structure LibraryRules (read : ReadInstr) (step : LibraryStep) : Prop where
  call : ∀ p xs f d g x y o q a b, read p.main f 0 = some (.access (.call d g x y o)) →
    p.leaves.lookup g = some q → q.params.length = 2 →
    f.get (.reg x) = some (.word a) → f.get (.reg y) = some (.word b) →
    step p xs (.top f) = .more (Slice.suspend ⟨g,f,d⟩ (.top (two a b)))
  ret : ∀ p xs c f q r n, p.leaves.lookup c.id = some q → read q f 0 = some (.ret r) →
    f.get (.reg r) = some (.word n) → step p xs (Slice.suspend c (.top f)) =
      .more (.top (c.frame.write (.reg c.dst) (.word n)))
  blame : ∀ p xs c f q o x y site, p.leaves.lookup c.id = some q →
    read q f 0 = some (.trap .requiresClause o) →
    read p.main c.frame 0 = some (.access (.call c.dst c.id x y site)) →
    step p xs (Slice.suspend c (.top f)) = .stop (.trap .requiresClause site)
  trap : ∀ p xs c f q k o, p.leaves.lookup c.id = some q →
    read q f 0 = some (.trap k o) → k ≠ .requiresClause →
    step p xs (Slice.suspend c (.top f)) = .stop (.trap k o)

def leafState (c : Saved Value) (f : Frame Value) : State :=
  ⟨c.id,frame f,[⟨0,frame c.frame,c.dst⟩]⟩

variable {step : LibraryStep} {p : Slice.Image} {c : Saved Value}

theorem slice_call (rules : LibraryRules read step) (op : read p.main f 0 = some (.access (.call d g x y o)))
    (leaf : p.leaves.lookup g = some q) (arity : q.params.length = 2)
    (left : f.get (.reg x) = some (.word a)) (right : f.get (.reg y) = some (.word b))
    (ha : a < 2^32) (hb : b < 2^32) (xs : Slice.Views) (code : Code) (m : Memory) (bytes : List Nat) :
    let c : Saved Value := ⟨g,f,d⟩
    step p xs (.top f) = .more (Slice.suspend c (.top (two a b))) ∧
      execute code .frozen (stack (.top f)) m
        {action := .direct d 32 g [param x 0 32,param y 1 32] bytes,origin := o} =
        .tick (.run (leafState c (two a b))) m.enter := by
  refine ⟨rules.call _ _ _ _ _ _ _ _ _ _ _ op leaf arity left right,?_⟩
  have bind : bindArgs (stack (.top f)) [param x 0 32,param y 1 32] = some (frame (two a b)).get := by
    have acceptA : Input.accepts (.leaf (.word 32)) (.word a) := decide_eq_true ha
    have acceptB : Input.accepts (.leaf (.word 32)) (.word b) := decide_eq_true hb
    simp [bindArgs,projectField,stack,Stack.top,frame,param,left,right,datum,Datum.readPath,
      acceptA,acceptB,two,guard]
    funext t
    by_cases first : t = .slot 0 <;> by_cases second : t = .slot 1 <;> simp [first,second,datum]
  simp only [execute,bind]
  rfl

theorem slice_return (rules : LibraryRules read step) (leaf : p.leaves.lookup c.id = some q)
    (op : read q f 0 = some (.ret r)) (result : f.get (.reg r) = some (.word n))
    (xs : Slice.Views) (code : Code) (m : Memory) :
    let resumed := Stack.top (c.frame.write (.reg c.dst) (.word n))
    step p xs (Slice.suspend c (.top f)) = .more resumed ∧
      execute code .frozen (leafState c f) m {action := .ret r} = .tick (.run (stack resumed)) m.leave := by
  refine ⟨rules.ret _ _ _ _ _ _ _ leaf op result,?_⟩
  have live : (frame f).get (.reg r) = some (.word n) := by simp [frame,result,datum]
  simp only [execute,stack,Stack.top,leafState,live,Saved.resume,frame_write,List.map_nil,datum]

theorem slice_blame (rules : LibraryRules read step) (leaf : p.leaves.lookup c.id = some q)
    (op : read q f 0 = some (.trap .requiresClause o))
    (caller : read p.main c.frame 0 = some (.access (.call c.dst c.id x y site)))
    (hit : fetch code ⟨0,c.frame.block,c.frame.pc⟩ = some call) (same : call.origin = site)
    (xs : Slice.Views) (m : Memory) :
    step p xs (Slice.suspend c (.top f)) = .stop (.trap .requiresClause site) ∧
      execute code .frozen (leafState c f) m {action := .trap 4,origin := o} =
        finish (leafState c f) m (.trap 4 site (some 0)) := by
  refine ⟨rules.blame _ _ _ _ _ _ _ _ _ leaf op caller,?_⟩
  simp [execute,terminalExit,leafState,frame,blame,hit,same]

theorem slice_trap (rules : LibraryRules read step) (leaf : p.leaves.lookup c.id = some q)
    (op : read q f 0 = some (.trap k o)) (other : k ≠ .requiresClause)
    (xs : Slice.Views) (code : Code) (m : Memory) :
    step p xs (Slice.suspend c (.top f)) = .stop (.trap k o) ∧
      execute code .frozen (leafState c f) m {action := .trap (tag k),origin := o} =
        finish (leafState c f) m (.trap (tag k) o) := by
  have ne : tag k ≠ 4 := by cases k <;> first | contradiction | decide
  exact ⟨rules.trap _ _ _ _ _ _ _ leaf op other,by simp [execute,terminalExit,ne]⟩

end Oath.BIR.Generic.Legacy
