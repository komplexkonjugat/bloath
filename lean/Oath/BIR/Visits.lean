import Oath.BIR.Machine

/- A single logical replacement in the entry. No assumption about a
   candidate run enters the proof. Progress of the original finite normal
   run supplies the operand facts on *every* visit, including back edges. -/
namespace Oath.BIR.Opt

structure Site where
  block : Nat
  pc : Nat
  deriving DecidableEq, Repr

inductive Arithmetic where
  | add | sub | mul | div | rem
  deriving DecidableEq, Repr

def Arithmetic.bin : Arithmetic → Bin
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem

def Arithmetic.Defined (t : Ty) (x y : Nat) : Arithmetic → Prop
  | .add => x+y < 2^t.bits
  | .sub => y ≤ x ∧ (t = .i64 → x-y < 2^63)
  | .mul => x*y < 2^t.bits
  | .div | .rem => y ≠ 0

inductive Edit where
  | binary (d : Nat) (t : Ty) (op : Arithmetic) (x y : Nat) (origin : Origin)
  | load (d slot i : Nat) (origin : Origin)
  | store (slot i src : Nat) (origin : Origin)
  deriving DecidableEq, Repr

def Edit.instr (e : Edit) (inferred : Bool) : Instr :=
  let b := if inferred then Bounds.proved else .checked
  match e with
  | .binary d t op x y o => .binary d t op.bin inferred x y o
  | .load d slot i o => .memory (.load d slot i b o)
  | .store slot i src o => .memory (.store slot i src b o)

theorem Edit.distinct (e : Edit) : e.instr false ≠ e.instr true := by
  cases e <;> simp [Edit.instr]

def Edit.Defined (s : State) : Edit → Prop
  | .binary _ t op x y _ => ∃ a b, s.frame.get (.reg x) = some (.word a) ∧
      s.frame.get (.reg y) = some (.word b) ∧ op.Defined t a b
  | .load _ slot i _ => ∃ n a j, s.frame.get (.slot slot) = some (.bytes n a) ∧
      s.frame.get (.reg i) = some (.word j) ∧ j < n
  | .store slot i src _ => ∃ n a j v, s.frame.get (.slot slot) = some (.bytes n a) ∧
      s.frame.get (.reg i) = some (.word j) ∧ s.frame.get (.reg src) = some (.word v) ∧ j < n

def Site.Here (j : Site) (f : Frame α) := f.block = j.block ∧ f.pc = j.pc
def Site.Active (j : Site) (s : State) := s.id = 0 ∧ j.Here s.frame

def Site.get (j : Site) (p : Program) := p.blocks[j.block]?.bind (·[j.pc]?)

def Site.put (j : Site) (p : Program) (i : Instr) : Program :=
  let block := p.blocks[j.block]?.getD []
  {p with blocks := p.blocks.set j.block (block.set j.pc i)}

structure Change (p q : Program) (j : Site) (e : Edit) : Prop where
  before : j.get p = some (e.instr false)
  after : q = j.put p (e.instr true)

theorem Change.starts (c : Change p q j e) (x : Nat → Nat) : start q x = start p x := by
  rw [c.after]; rfl

theorem Change.fetch (c : Change p q j e) (f : Frame α) (id : Nat) :
    (id = 0 ∧ j.Here f → f.fetch p id = some (e.instr false) ∧ f.fetch q id = some (e.instr true)) ∧
    (¬(id = 0 ∧ j.Here f) → f.fetch q id = f.fetch p id) := by
  obtain ⟨b,hb,hi⟩ := Option.bind_eq_some_iff.mp c.before
  have lt := List.getElem?_eq_some_iff.mp hb
  have pc := List.getElem?_eq_some_iff.mp hi
  rw [c.after]
  cases id with
  | succ => exact ⟨fun h => (nomatch h.1),fun _ => rfl⟩
  | zero =>
    simp only [Frame.fetch,Program.lookup,Site.put,hb,Option.getD_some,
      Option.bind_eq_bind,Option.bind_some,true_and,Site.Here]
    constructor
    · rintro ⟨u,v⟩
      simp only [u,v,hb,hi,List.getElem?_set_self lt.1,List.getElem?_set_self pc.1,
        Option.bind_some,and_self]
    · intro away
      by_cases k : f.block = j.block
      · have diff : j.pc ≠ f.pc := fun eq => away ⟨k,eq.symm⟩
        simp only [k,hb,List.getElem?_set_self lt.1,List.getElem?_set_ne diff,Option.bind_some]
      · rw [List.getElem?_set_ne (Ne.symm k)]

theorem Change.nonidentity (c : Change p q j e) : p ≠ q := by
  intro same
  have hit := (c.fetch (α := Value) ⟨j.block,j.pc,fun _ => none⟩ 0).1 ⟨rfl,rfl,rfl⟩
  rw [same] at hit
  exact e.distinct (Option.some.inj (hit.1.symm.trans hit.2))

def Good : Move → Prop
  | .more _ | .stop (.normal _) => True
  | _ => False

theorem arithmetic_defined (op : Arithmetic) (k : Nat → Move)
    (ok : Good (arithmetic t op.bin false o x y k)) :
    op.Defined t x y ∧ arithmetic t op.bin true o x y k = arithmetic t op.bin false o x y k := by
  cases op <;> simp only [Arithmetic.bin,Arithmetic.Defined,arithmetic] at *
  all_goals repeat' split at ok
  all_goals simp_all [Good]

theorem index_defined (ok : Good (atIndex n j .checked o k)) :
    j < n ∧ atIndex n j .proved o k = atIndex n j .checked o k := by
  by_cases h : j < n <;> simp_all [atIndex,Good]

theorem replacement {s : State} {e : Edit} (old : s.frame.fetch p s.id = some (e.instr false))
    (new : s.frame.fetch q s.id = some (e.instr true)) (ok : Good (step p mode depth s)) :
    e.Defined s ∧ step q mode depth s = step p mode depth s := by
  simp only [step,old,new] at *
  cases e <;> simp only [Edit.Defined,Edit.instr,memoryStep] at *
  · split at ok
    · rename_i a b ha hb
      simp only [ha,hb]
      have result := arithmetic_defined _ _ ok
      exact ⟨⟨a,b,rfl,rfl,result.1⟩,result.2⟩
    · contradiction
  · split at ok
    · rename_i n a i ha hi
      simp only [ha,hi]
      exact ⟨⟨n,a,i,rfl,rfl,(index_defined ok).1⟩,(index_defined ok).2⟩
    · contradiction
  · split at ok
    · rename_i n a i v ha hi hv
      simp only [ha,hi,hv]
      exact ⟨⟨n,a,i,v,rfl,rfl,rfl,(index_defined ok).1⟩,(index_defined ok).2⟩
    · contradiction

theorem Change.step_eq (c : Change p q j e) (ok : Good (step p mode depth s)) :
    (j.Active s → e.Defined s) ∧ step q mode depth s = step p mode depth s := by
  by_cases active : j.Active s
  · obtain ⟨a,b⟩ := (c.fetch s.frame s.id).1 active
    have same := replacement a b ok
    exact ⟨fun _ => same.1,same.2⟩
  · exact ⟨fun h => False.elim (active h),by simp only [step,(c.fetch s.frame s.id).2 active]⟩

def Preservation (old new : State → Move) (init : State) (n : Nat) (safe : State → Prop) :=
  Finishes new init (.normal n) ∧
  ∀ s, (Reaches new init s ↔ Reaches old init s) ∧
    (Reaches old init s → safe s ∧ new s = old s)

theorem transfer (fin : Finishes old init (.normal n))
    (localStep : ∀ s, Good (old s) → safe s ∧ new s = old s) :
    Preservation old new init n safe := by
  have atReach (s) (path : Reaches old init s) : safe s ∧ new s = old s := by
    apply localStep
    rcases fin.progress path with last | ⟨_,move,_⟩
    · rw [last]; trivial
    · rw [move]; trivial
  constructor
  · have go {s} (h : Finishes old s (.normal n)) (path : Reaches old init s) :
        Finishes new s (.normal n) := by
      generalize Outcome.normal n = result at h
      induction h with
      | stop last => exact .stop ((atReach _ path).2.trans last)
      | more move _ ih =>
        exact .more ((atReach _ path).2.trans move) (ih (path.more move))
    exact go fin .start
  intro s
  refine ⟨⟨?_,?_⟩,atReach s⟩
  · intro path
    induction path with
    | start => exact .start
    | more _ move ih => exact ih.more ((atReach _ ih).2.symm.trans move)
  · intro path
    induction path with
    | start => exact .start
    | more prior move ih => exact ih.more ((atReach _ prior).2.trans move)

theorem Change.preserve (c : Change p q j e) (fin : Executes p mode x (.normal n)) :
    Executes q mode x (.normal n) ∧
    Preservation (step p mode 0) (step q mode 0) (start p x) n
      (fun s => j.Active s → e.Defined s) := by
  have result := transfer fin (fun s good => c.step_eq (s := s) good)
  exact ⟨by rw [Executes,c.starts]; exact result.1,result⟩

end Oath.BIR.Opt
