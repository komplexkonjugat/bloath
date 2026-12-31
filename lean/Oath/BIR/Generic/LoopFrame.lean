import Oath.BIR.Generic.LoopValues
import Oath.BIR.Generic.Refuse

/- Only the live part of the frame is specified. The machine may still
   contain old registers, dead slots and the previous bytes. No read can
   use them until reconstruction has established a new binding. -/
namespace Oath.BIR.Generic.Loops
open Scalar
set_option backward.match.sparseCases false

abbrev Store := Frame Item

def site (l : Layout) (f : Store) : Site := ⟨l.entry,f.block,f.pc⟩

structure Agrees (l : Layout) (x : Inputs) (s : BIR.Values) (f : Store) (u : State) : Prop where
  here : point u = site l f
  top : u.saved = []
  live : ∀ j v, f.get j = some v → v.Valid x s ∧ u.frame.get j = some (v.datum x s)

theorem Agrees.goto (h : Agrees l x s f u) (j : Nat) :
    Agrees l x s (f.goto j) (u.goto j) :=
  ⟨congrArg (fun i => Site.mk i.definition j 0) h.here,h.top,h.live⟩

theorem Agrees.write (h : Agrees l x s f u) (hv : v.Valid x s) (d k) :
    Agrees l x s (f.write d v k) (u.write d (v.datum x s) k) := by
  refine ⟨congrArg (fun i => {i with pc := i.pc+1}) h.here,h.top,?_⟩
  intro j a read
  simp only [Stack.write,Frame.write] at read ⊢
  split at read
  · next eq => cases read; exact ⟨hv,ite_eq_left eq⟩
  · next ne =>
    split at read
    · contradiction
    · next notKilled => rw [ite_eq_right ne,ite_eq_right notKilled]; exact h.live _ _ read

def dropSlot (f : Store) (i : Nat) : Store :=
  ⟨f.block,f.pc+1,fun j => if j = .slot i then none else f.get j⟩

theorem Agrees.drop (h : Agrees l x s f u) (i) :
    Agrees l x s (dropSlot f i) (release u i) := by
  refine ⟨congrArg (fun j => {j with pc := j.pc+1}) h.here,h.top,?_⟩
  intro j v read
  simp only [release,dropSlot] at read ⊢
  split at read
  · contradiction
  · next ne => rw [ite_eq_right ne]; exact h.live _ _ read

def parameter : Register → Option Item
  | .num t (.input i) => some (.num t (.input i))
  | _ => none

def initial (l : Layout) : Store :=
  ⟨0,0,fun j => ((Scalar.initial l).get j).bind parameter⟩

theorem initial_agrees (small : InBounds (l.params.map Prod.snd) x) :
    Agrees l x emptyValues (initial l) (state l x (Scalar.initial l)) := by
  refine ⟨rfl,rfl,?_⟩
  intro j v read
  obtain ⟨r,old,eq⟩ := Option.bind_eq_some_iff.mp read
  have valid := initial_valid (l := l) small _ _ old
  simp only [state,old,Option.map_some]
  cases r with
  | bit => contradiction
  | num t a =>
    cases a <;> try contradiction
    cases eq; exact ⟨valid,rfl⟩

inductive Kind where
  | num (ty : Ty)
  | bit
  | bytes (size : Nat)
  | flags (size : Nat)
  deriving DecidableEq

def Kind.field : Kind → FieldTy
  | .num _ => .num
  | .bit => .bit
  | .bytes n | .flags n => .bytes n

def Kind.variable (i : Nat) : Kind → Item
  | .num t => .num t (.field i)
  | .bit => .bit (.field i)
  | .bytes n => .bytes n (.buffer i)
  | .flags n => .flags n

def Item.kind : Item → Kind
  | .num t _ => .num t
  | .bit _ => .bit
  | .bytes n _ => .bytes n
  | .flags n => .flags n

def Item.value (x : Inputs) (s : BIR.Values) : Item → Contents
  | .num _ a => {num := a.eval x s}
  | .bit c => {bit := c.eval x s}
  | .bytes _ a => {bytes := a.eval x s}
  | .flags n => {bytes := (inputWords 0 n).eval x s}

abbrev Capture := Nat × Nat × Ty
abbrev Cells := List (Nat × Kind)
abbrev Transfer := List (Nat × Item)

structure Cut where
  preheader : Nat
  header : Nat
  latch : Nat
  captures : List Capture
  arrays : List (Nat × Nat)
  cells : Cells
  deriving DecidableEq

def schema (xs : Transfer) : Cells := xs.map fun (i,v) => (i,v.kind)
def fields (cs : Cells) : Fields := cs.map fun (i,k) => (i,k.field)

def transfer (x : Inputs) (s : BIR.Values) : Transfer → BIR.Values
  | [] => emptyValues
  | (i,v)::xs => fun j => if i = j then v.value x s else transfer x s xs j

def gather (f : Store) : Cells → Option Transfer
  | [] => some []
  | (i,k)::cs => do
    let v ← f.get (.slot i)
    if v.kind = k then return (i,v)::(← gather f cs) else none

theorem gather_schema (ok : gather f cs = some xs) : schema xs = cs := by
  induction cs generalizing xs with
  | nil => cases ok; rfl
  | cons head cs ih =>
    obtain ⟨i,k⟩ := head
    obtain ⟨v,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq
    · next same =>
      obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp eq
      cases eq
      change (i,v.kind)::schema tail = (i,k)::cs
      rw [same,ih rest]
    · contradiction

def capture (f : Store) (c : Capture) : Bool :=
  match f.get (.slot c.1) with
  | some (.num t (.input i)) => decide ((i,t) = c.2)
  | _ => false

def arrayCapture (f : Store) (c : Nat × Nat) : Bool :=
  match f.get (.slot c.1) with
  | some (.flags n) => decide (n = c.2)
  | _ => false

def Cut.snapshot (cut : Cut) (f : Store) : Option Transfer :=
  if cut.captures.all (capture f) && cut.arrays.all (arrayCapture f) then gather f cut.cells else none

def Cut.frame (cut : Cut) : Store :=
  ⟨cut.header,0,fun
    | .reg _ => none
    | .slot j =>
      match cut.cells.lookup j with
      | some k => some (k.variable j)
      | none =>
        match cut.arrays.lookup j with
        | some n => some (.flags n)
        | none => (cut.captures.lookup j).map fun (i,t) => .num t (.input i)⟩

-- Use just the two constructive equality laws for slot lookup.
local instance : ReflBEq Nat where
  rfl := Nat.beq_refl _
local instance : LawfulBEq Nat where
  eq_of_beq := Nat.eq_of_beq_eq_true

theorem capture_read {cs : List Capture} {f : Store} (caps : cs.all (capture f) = true)
    (get : cs.lookup j = some (i,t)) :
    f.get (.slot j) = some (.num t (.input i)) := by
  obtain ⟨left,_,rfl,_⟩ := List.lookup_eq_some_iff.mp get
  have hit := List.all_eq_true.mp caps (j,i,t) (List.mem_append_right left (.head _))
  simp only [capture] at hit
  split at hit
  · next u k h =>
    cases of_decide_eq_true hit; exact h
  · contradiction

theorem array_read {cs : List (Nat × Nat)} {f : Store} (caps : cs.all (arrayCapture f) = true)
    (get : cs.lookup j = some n) : f.get (.slot j) = some (.flags n) := by
  obtain ⟨left,_,rfl,_⟩ := List.lookup_eq_some_iff.mp get
  have hit := List.all_eq_true.mp caps (j,n) (List.mem_append_right left (.head _))
  simp only [arrayCapture] at hit
  split at hit
  · next size h =>
    cases of_decide_eq_true hit; exact h
  · contradiction

theorem gather_read (ok : gather f cs = some xs) (get : cs.lookup j = some k) :
    ∃ v, f.get (.slot j) = some v ∧ v.kind = k ∧ transfer x s xs j = v.value x s := by
  induction cs generalizing xs with
  | nil => contradiction
  | cons head cs ih =>
    obtain ⟨i,u⟩ := head
    obtain ⟨v,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq
    · next same =>
      obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp eq
      cases eq
      by_cases h : i = j
      · subst i
        simp only [List.lookup_cons_self,Option.some.injEq] at get
        exact ⟨v,read,same.trans get,by simp [transfer]⟩
      · simp only [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm h)] at get
        simp only [transfer,ite_eq_right h]
        exact ih rest get
    · contradiction

theorem Agrees.snapshot {cut : Cut} (h : Agrees l x s f u) (ok : cut.snapshot f = some xs) :
    Agrees l x (transfer x s xs) cut.frame (u.goto cut.header) := by
  unfold Cut.snapshot at ok
  split at ok
  · next caps =>
    obtain ⟨params,arrays⟩ := Bool.and_eq_true_iff.mp caps
    refine ⟨(h.goto cut.header).here,h.top,?_⟩
    intro j v read
    cases j with
    | reg => contradiction
    | slot j =>
      simp only [Cut.frame] at read
      split at read
      · next k get =>
        cases read
        obtain ⟨a,old,rfl,value⟩ := gather_read (x := x) (s := s) ok get
        have live := h.live _ _ old
        cases a <;> simp only [Item.kind,Kind.variable,Item.Valid,Word.eval,Bytes.eval,Cond.eval,
          Item.datum,value,Item.value] <;> exact live
      · split at read
        · next n get => cases read; exact h.live _ _ (array_read arrays get)
        · obtain ⟨⟨i,t⟩,get,rfl⟩ := Option.map_eq_some_iff.mp read
          exact h.live _ _ (capture_read params get)
  · contradiction

end Oath.BIR.Generic.Loops
