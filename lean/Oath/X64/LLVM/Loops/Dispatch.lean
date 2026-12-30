import Oath.X64.LLVM.Loops.Footprint

namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Value Transfer)
set_option backward.match.sparseCases false

structure Context where
  facts : Facts
  lo : Int
  last : Bool

structure Frame where
  file : File
  base : Option Int
  events : List Event
  flag : Option (Nat × Expr) := none
  probed : Int := 0

def Frame.probe (s : Frame) := decide (s.probed - s.file.sp = Probe.page)
def Frame.atPC (s : Frame) (pc : Nat) := {s with file := {s.file with pc}}
def Frame.set (s : Frame) (f : File) := {s with file := f,flag := none}
def Frame.special (s : Frame) (f : File) (i : Nat) (v : Expr) :=
  {s with file := f,flag := some (i,v)}

def Extra (ρ : Inputs) (g : Flags) (f : Option (Nat × Expr)) :=
  ∀ i x, f = some (i,x) → (g.test i).map Bool.toNat = some (x.eval ρ)

theorem noFlag (ρ g) : Extra ρ g none := fun _ _ e => nomatch e

def Dropped (c : Context) (es : List Event) := c.last = true ∧ es = []
def Frame.available (s : Frame) (c : Context) := s.base.isNone || (c.last && s.events.isEmpty)

def Pending (b : World) (c : Context) (m : ByteMap) (base : Option Int) (es : List Event)
    (result : Heap) :=
  Dropped c es ∨ ∃ h, Resident b c.lo m base h ∧ Trace b.arg h es result

structure HoldsAt (b : World) (c : Context) (j : Option Continuation) (n : Nat) (t : Heap)
    (s : Frame) (m : Machine) : Prop where
  rel : Rel b j n s.file m
  safe : Safe b c.lo m.core.mem
  pending : Pending b c m.core.mem s.base s.events t
  flags : Extra b.arg m.core.flags s.flag

variable {b : World} {c : Context} {j : Option Continuation} {n : Nat}
  {m : Machine} {s : Frame} {t : Heap}

theorem HoldsAt.atPC (v : HoldsAt b c j n t s m) (pc : Nat) :
    HoldsAt b c j n t (s.atPC pc) {m with core := {m.core with pc}} :=
  ⟨v.rel.atPC pc,v.safe,v.pending,v.flags⟩

theorem HoldsAt.other (v : HoldsAt b c j n t s m) (ok : s.available c) (u : ByteMap) :
    Pending b c u s.base s.events t := by
  rcases Bool.or_eq_true_iff.mp ok with empty|done
  · have eq := Option.isNone_iff_eq_none.mp empty
    have p := v.pending
    rw [eq] at p ⊢
    rcases p with dead|⟨h,r,tr⟩
    · exact .inl dead
    · exact .inr ⟨h,r.other u,tr⟩
  · obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp done
    exact .inl ⟨a,List.isEmpty_iff.mp z⟩

theorem HoldsAt.head (v : HoldsAt b c j n t s m) (eq : s.events = x::xs) :
    ∃ h a, Resident b c.lo m.core.mem s.base h ∧ Touch b.arg h x a ∧ Trace b.arg a xs t := by
  have p := v.pending
  rw [eq] at p
  rcases p with ⟨_,bad⟩|⟨h,r,tr⟩
  · contradiction
  cases tr with
  | cons step tail => exact ⟨_,_,r,step,tail⟩

def Runs (c : Context) (s : Frame) (op : Mnemonic) (args : List Operand) (u : Frame) :=
  ∀ {b j n t m}, TrueAt c.facts b.arg → HoldsAt b c j n t s m →
    ∃ z, m.core.dispatch op args = .ok z ∧ HoldsAt b c j n t u {m with core := z}

abbrev Transition (c : Context) (s : Frame) (op : Mnemonic) (args : List Operand) :=
  {u : Frame // Runs c s op args u}

abbrev Recorded (c : Context) (s : Frame) (op : Mnemonic) (args : List Operand) :=
  {u : Frame // ∀ {b j n t m}, TrueAt c.facts b.arg → HoldsAt b c j n t s m →
    ∃ z, m.core.dispatch op args = .ok z ∧ HoldsAt b c j n t u {m with core := z} ∧
      ProbeAction b.sp m.core z.mem s.probed s.file.sp op args u.probed u.file.sp}

-- A scalar operation can be reused only with an independent check of
-- its write footprint. Missing or unsupported operands never count as a
-- successful transition.
def PureMem (mem : ByteMap) (x : Effect State) := ∀ z, x = .ok z → z.mem = mem

theorem bindMem {e : Effect α} {k : α → Effect State}
    (h : ∀ x, PureMem mem (k x)) : PureMem mem (e >>= k) := by
  cases e with
  | error => intro z eq; contradiction
  | ok x => exact h x

theorem writeReg (s : State) (i w h v) : PureMem s.mem (s.write (.reg i w h) v) := by
  unfold State.write
  apply bindMem
  intro x z eq
  cases eq; rfl

theorem noWrite (s : State) : PureMem s.mem (.ok s) := by intro z eq; cases eq; rfl

def reuse (s : Frame) (c : Context) (op : Mnemonic) (args : List Operand) (u : File)
    (run : ∀ {b j n m}, Rel b j n s.file m → Core b j n m u (m.core.dispatch op args))
    (mem : ∀ a : State, PureMem a.mem (a.dispatch op args)) : Transition c s op args :=
  ⟨s.set u,by
    intro b j n t m _ v
    obtain ⟨a,e,r⟩ := run v.rel
    have same := mem _ _ e
    exact ⟨a,e,r,same.symm ▸ v.safe,same.symm ▸ v.pending,noFlag _ _⟩⟩

def ordinary (s : Frame) (c : Context) (op : Mnemonic) (args : List Operand)
    (attempt : Option File)
    (run : ∀ {b j n m u}, Rel b j n s.file m → attempt = some u →
      Core b j n m u (m.core.dispatch op args))
    (mem : ∀ a : State, PureMem a.mem (a.dispatch op args)) : Option (Transition c s op args) :=
  match attempt with
  | none => none
  | some u => some (reuse s c op args u (fun r => run r rfl) mem)

def route (fs : Facts) : Transfer → Option File
  | .go f => some f
  | .test x yes no => do return if ← select fs x then yes else no

theorem routed (env : TrueAt fs ρ) (ok : route fs a = some u) : a.move.pick ρ = .run u := by
  cases a with
  | go => cases ok; rfl
  | test x y n =>
    obtain ⟨b,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have test := selected h env
    cases b
    · rw [Transfer.move,branch_pick,ite_eq_right (of_decide_eq_false test)]; rfl
    · rw [Transfer.move,branch_pick,ite_eq_left (of_decide_eq_true test)]; rfl

def cmov (s : Frame) (c : Context) (k i w : Nat) (h : Bool) (a : Operand) :
    Option (Transition c s (.cmov k) [.reg i w h,a]) :=
  match eq : s.file.cmov k (.reg i w h) a with
  | none => none
  | some t =>
    match sel : route c.facts t with
    | none => none
    | some u => some ⟨s.set u,by
      intro b j n r m env v
      obtain ⟨f,pick,z,step,rel⟩ := v.rel.cmov eq
      cases Node.run.inj (pick.symm.trans (routed env sel))
      have clean : PureMem m.core.mem (m.core.pair (.cmov k) (.reg i w h) a) := by
        unfold State.pair
        dsimp only
        apply bindMem; intro x
        apply bindMem; intro b
        cases b
        · rw [ite_eq_right Bool.false_ne_true]
          split
          · apply bindMem; intro; apply writeReg
          · exact noWrite _
        · rw [ite_eq_left rfl]; apply writeReg
      have same := clean _ step
      exact ⟨z,step,rel,same.symm ▸ v.safe,same.symm ▸ v.pending,noFlag _ _⟩⟩

def predicate (s : Frame) (i : Nat) : Option Expr :=
  match s.flag with
  | some (j,x) => if i = j then some x else none
  | none => s.file.flags.predicate i

theorem pred_ok (v : HoldsAt b c j n t s m) (ok : predicate s k = some x) :
    (m.core.flags.test k).map Bool.toNat = some (x.eval b.arg) := by
  unfold predicate at ok
  split at ok
  · next i y eq =>
    split at ok <;> try contradiction
    next same => cases ok; exact v.flags _ _ (same.symm ▸ eq)
  · exact v.rel.flags _ _ ok

def takeBranch (s : Frame) (c : Context) (cc : Nat) : Option Bool := do
  let x ← predicate s (cc/2)
  let b ← select c.facts x
  return if cc%2 == 0 then b else !b

theorem tested {taken : Bool} (v : HoldsAt b c j n t s m) (env : TrueAt c.facts b.arg)
    (ok : takeBranch s c cc = some taken) : m.core.condition cc = .ok taken := by
  obtain ⟨x,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,choice,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨k,get,val⟩ := Option.map_eq_some_iff.mp (pred_ok v hit)
  have test := selected choice env
  rw [← val] at test
  have same : k = a := by cases k <;> exact test
  rw [State.condition,Flags.condition,get,Option.map_some,same]; rfl

def jump (s : Frame) (c : Context) (x w : Nat) : Transition c s .jmp [.rel x w] :=
  ⟨s.atPC (Word.wrap 64 (s.file.pc + Word.signed w x)),by
    intro b j n t m _ v
    refine ⟨_,?_,v.atPC _⟩
    unfold State.dispatch State.single State.target
    simp only [v.rel.pc,bind,pure,Except.bind,Except.pure]⟩

def jcc (s : Frame) (c : Context) (cc x w : Nat) : Option (Transition c s (.jcc cc) [.rel x w]) :=
  match ok : takeBranch s c cc with
  | none => none
  | some a => some ⟨if a then s.atPC (Word.wrap 64 (s.file.pc + Word.signed w x)) else s,by
    intro b j n t m env v
    have take := tested v env ok
    cases a
    · refine ⟨m.core,?_,v⟩
      unfold State.dispatch State.single
      simp only [take,bind,Except.bind]; rfl
    · refine ⟨_,?_,v.atPC _⟩
      unfold State.dispatch State.single State.target
      simp only [take,v.rel.pc,bind,pure,Except.bind,Except.pure,ite_true]⟩

def ordinaryPair (s : Frame) (c : Context) (i w : Nat) (h : Bool) (a : Operand) :
    (op : Mnemonic) → Option (Transition c s op [.reg i w h,a])
  | .mov => ordinary s c _ _ (s.file.copy false (.reg i w h) a) (fun r e => r.copy e)
      (by intro; apply bindMem; intro; apply writeReg)
  | .movzx => ordinary s c _ _ (s.file.copy true (.reg i w h) a) (fun r e => r.copy e)
      (by intro; apply bindMem; intro; apply writeReg)
  | .lea => match a with
    | .mem addr size => ordinary s c _ _ (s.file.lea (.reg i w h) addr) (fun r e => r.lea (size := size) e)
        (by intro; apply bindMem; intro; apply writeReg)
    | _ => none
  | .cmov k => cmov s c k i w h a
  | .add => ordinary s c _ _ (s.file.sum false (.reg i w h) a) (fun r e => r.sum e)
      (by intro; apply bindMem; intro; apply bindMem; intro; apply writeReg)
  | .sub => ordinary s c _ _ (s.file.sum true (.reg i w h) a) (fun r e => r.sum e)
      (by intro; apply bindMem; intro; apply bindMem; intro; apply writeReg)
  | .and => ordinary s c _ _ (s.file.logical .band (.reg i w h) a) (fun r e => r.logical .band e)
      (by intro; apply bindMem; intro; apply bindMem; intro; apply writeReg)
  | .or => ordinary s c _ _ (s.file.logical .bor (.reg i w h) a) (fun r e => r.logical .bor e)
      (by intro; apply bindMem; intro; apply bindMem; intro; apply writeReg)
  | .xor => ordinary s c _ _ (s.file.logical .xor (.reg i w h) a) (fun r e => r.logical .xor e)
      (by intro; apply bindMem; intro; apply bindMem; intro; apply writeReg)
  | .shl => match a with
    | .imm x _ => ordinary s c _ _ (s.file.shift .shl (.reg i w h) x) (fun r e => r.shifted .shl e)
        (by intro; apply bindMem; intro; apply writeReg)
    | _ => none
  | .shr => match a with
    | .imm x _ => ordinary s c _ _ (s.file.shift .shr (.reg i w h) x) (fun r e => r.shifted .shr e)
        (by intro; apply bindMem; intro; apply writeReg)
    | _ => none
  | _ => none

def compare (s : Frame) (c : Context) (d a : Operand) (test : Bool) :
    Option (Transition c s (if test then .test else .cmp) [d,a]) :=
  ordinary s c _ _ (s.file.compare test d a)
    (by intro b j n m u r e; cases test <;> exact r.compare e)
    (by intro; cases test <;> apply bindMem <;> intro <;> apply bindMem <;> intro <;> exact noWrite _)

end Oath.X64.LLVM.Loops
