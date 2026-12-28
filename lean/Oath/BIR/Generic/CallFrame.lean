import Oath.BIR.Generic.Calls
import Oath.BIR.Generic.Simulation

/- A symbolic activation has the machine's frame and saved destinations.
   The tail below the reconstructed region is arbitrary. Introducing a
   result binder must preserve every live value above that tail, including
   earlier siblings and callers of inlined helpers. -/
namespace Oath.BIR.Generic.Recursion
open Scalar
set_option backward.match.sparseCases false

inductive Item where
  | scalar (v : Register)
  | pair (a b : Num)

abbrev Store := Stack Item
abbrev Tail := List (Saved Datum)
abbrev Cells := Loc → Option Item

def Item.datum (x : Inputs) : Item → Datum
  | .scalar v => .word (v.eval x)
  | .pair a b => .tuple [.word (a.eval x),.word (b.eval x)]

def Item.Valid (x : Inputs) : Item → Prop
  | .scalar v => v.Valid x
  | .pair a b => a.eval x < 2^63 ∧ b.eval x < 2^63

def Live (x : Inputs) (get : Cells) := ∀ j v, get j = some v → v.Valid x

structure Valid (x : Inputs) (s : Store) : Prop where
  frame : Live x s.frame.get
  saved : ∀ f ∈ s.saved, Live x f.frame.get

def mapFrame (g : α → β) (f : Frame α) : Frame β :=
  ⟨f.block,f.pc,fun j => (f.get j).map g⟩

def mapSaved (g : α → β) (f : Saved α) : Saved β :=
  ⟨f.id,mapFrame g f.frame,f.dst⟩

def realize (x : Inputs) (tail : Tail) (s : Store) : State :=
  ⟨s.id,mapFrame (Item.datum x) s.frame,s.saved.map (mapSaved (Item.datum x)) ++ tail⟩

def site (s : Store) : Site := ⟨s.id,s.frame.block,s.frame.pc⟩

def scopes (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => (scopes m n).enter

def active (w : World) (s : Store) : World := {w with memory := scopes w.memory s.saved.length}

theorem read (h : s.frame.get j = some v) (x tail) :
    (realize x tail s).frame.get j = some (v.datum x) := by
  simp only [realize,mapFrame,h,Option.map_some]

theorem Live.write {f : Frame Item} (h : Live x f.get) (hv : v.Valid x) (d k) :
    Live x (f.write d v k).get := by
  intro j u get
  simp only [Frame.write] at get
  split at get
  · cases get; exact hv
  · split at get
    · contradiction
    · exact h _ _ get

theorem Valid.write (h : Valid x s) (hv : v.Valid x) (d k) : Valid x (s.write d v k) :=
  ⟨h.frame.write hv d k,h.saved⟩

theorem map_write (g : α → β) (f : Frame α) (d v k) :
    mapFrame g (f.write d v k) = (mapFrame g f).write d (g v) k := by
  simp only [mapFrame,Frame.write]
  congr 1
  funext j
  split <;> first | rfl | (split <;> rfl)

theorem realize_write (s : Store) (d v k) :
    realize x tail (s.write d v k) = (realize x tail s).write d (v.datum x) k := by
  simp only [realize,Stack.write,map_write]

def drop (s : Store) (i : Nat) : Store :=
  {s with frame := ⟨s.frame.block,s.frame.pc+1,fun j => if j = .slot i then none else s.frame.get j⟩}

theorem Valid.drop (h : Valid x s) (i : Nat) : Valid x (drop s i) := by
  refine ⟨?_,h.saved⟩
  intro j v get
  simp only [Recursion.drop] at get
  split at get
  · contradiction
  · exact h.frame _ _ get

theorem realize_drop (s : Store) (i : Nat) :
    realize x tail (drop s i) = release (realize x tail s) i := by
  simp only [realize,mapFrame,release,drop]
  congr 2
  funext j
  split <;> rfl

def extend (a b : α) (x : Nat → α) : Nat → α
  | 0 => a
  | 1 => b
  | i+2 => x i

def liftNum : Num → Num
  | .input i => .input (i+2)
  | .lit n => .lit n
  | .add a b => .add (liftNum a) (liftNum b)
  | .sub a b => .sub (liftNum a) (liftNum b)
  | .mul a b => .mul (liftNum a) (liftNum b)
  | .half a => .half (liftNum a)
  | .div a b => .div (liftNum a) (liftNum b)
  | .rem a b => .rem (liftNum a) (liftNum b)
  | .narrow w a => .narrow w (liftNum a)
  | .zip op w a b => .zip op w (liftNum a) (liftNum b)
  | .shl w a b => .shl w (liftNum a) (liftNum b)
  | .shr a b => .shr (liftNum a) (liftNum b)

def liftPred : Pred → Pred
  | .lit c => .lit c
  | .eq a b => .eq (liftNum a) (liftNum b)
  | .le a b => .le (liftNum a) (liftNum b)
  | .lt a b => .lt (liftNum a) (liftNum b)
  | .fits t a => .fits t (liftNum a)
  | .neg a => .neg (liftPred a)
  | .both a b => .both (liftPred a) (liftPred b)
  | .choose a b c => .choose (liftPred a) (liftPred b) (liftPred c)

def Item.lift : Item → Item
  | .scalar (.num t a) => .scalar (.num t (liftNum a))
  | .scalar (.bit c) => .scalar (.bit (liftPred c))
  | .pair a b => .pair (liftNum a) (liftNum b)

theorem lifted_num (v : Num) : (liftNum v).eval (extend a b x) = v.eval x := by
  induction v <;> simp only [liftNum,Num.eval, *] <;> rfl

theorem lifted_pred (v : Pred) : (liftPred v).eval (extend a b x) = v.eval x := by
  induction v <;> simp only [liftPred,Pred.eval,lifted_num, *]

theorem lifted_item (v : Item) :
    v.lift.datum (extend a b x) = v.datum x ∧ (v.lift.Valid (extend a b x) ↔ v.Valid x) := by
  cases v with
  | scalar r => cases r <;>
      simp [Item.lift,Item.datum,Item.Valid,Register.eval,Register.Valid,lifted_num,lifted_pred]
  | pair => simp [Item.lift,Item.datum,Item.Valid,lifted_num]

def lift (s : Store) : Store :=
  ⟨s.id,mapFrame Item.lift s.frame,s.saved.map (mapSaved Item.lift)⟩

theorem Live.lift {f : Frame Item} (h : Live x f.get) (a b) :
    Live (extend a b x) (mapFrame Item.lift f).get := by
  intro j v get
  obtain ⟨u,read,rfl⟩ := Option.map_eq_some_iff.mp get
  exact (lifted_item u).2.mpr (h _ _ read)

theorem Valid.lift (h : Valid x s) (a b) : Valid (extend a b x) (lift s) := by
  refine ⟨h.frame.lift a b,?_⟩
  intro f mem
  obtain ⟨g,found,rfl⟩ := List.mem_map.mp mem
  exact (h.saved _ found).lift a b

theorem realize_lift (s : Store) :
    realize (extend a b x) tail (lift s) = realize x tail s := by
  have val : Item.datum (extend a b x) ∘ Item.lift = Item.datum x :=
    funext fun v => (lifted_item v).1
  have saved : mapSaved (Item.datum (extend a b x)) ∘ mapSaved Item.lift =
      mapSaved (Item.datum x) := by
    funext f
    simp only [Function.comp_apply,mapSaved,mapFrame,Option.map_map,val]
  simp only [realize,lift,mapFrame,Option.map_map,val,List.map_map,saved]

def isPair (ty : Ty) := decide (ty = .pair)
def result (ty : Ty) (a b : Num) : Item :=
  if isPair ty then .pair a b else .scalar (.num ty a)
def value (ty : Ty) (a b : Nat) : Datum :=
  if isPair ty then .tuple [.word a,.word b] else .word a
def Fits (ty : Ty) (a b : Nat) :=
  if isPair ty then a < 2^63 ∧ b < 2^63 else a < 2^ty.bits

def bindResult (ty : Ty) (s : Store) (dst : Nat) :=
  (lift s).write (.reg dst) (result ty (.input 0) (.input 1))

theorem bind_result (h : Valid x s) (small : Fits ty a b) (tail : Tail) (d : Nat) (w : World) :
    let xs := extend a (if isPair ty then b else 0) x
    let u := bindResult ty s d
    Valid xs u ∧ realize xs tail u = (realize x tail s).write (.reg d) (value ty a b) ∧
      active w u = active w s := by
  dsimp only [bindResult]
  rw [realize_write,realize_lift]
  refine ⟨(h.lift _ _).write ?_ _ _,?_,?_⟩
  · unfold Fits at small
    unfold result
    cases eq : isPair ty <;> rw [eq] at small <;> exact small
  · unfold result value
    cases isPair ty <;> rfl
  · simp only [active,Stack.write,lift,List.length_map]

-- Each descriptor reads the original frame. This mirrors bindArgs,
-- including the check for duplicate destinations before entering.
def bind (f : Frame Item) : List Binding → Option Cells
  | [] => some (fun _ => none)
  | a::rest => do
    let .scalar (.num t n) ← f.get a.src | none
    guard (a.path = [] ∧ a.type = .leaf (.word t.width))
    let more ← bind f rest
    guard (more (.slot a.slot)).isNone
    return fun j => if j = .slot a.slot then some (.scalar (.num t n)) else more j

def concrete (x : Inputs) (get : Cells) : Values := fun j => (get j).map (Item.datum x)

theorem bind_sound {get : Cells} (h : Valid x s) (ok : bind s.frame args = some get) (tail : Tail) :
    Live x get ∧ bindArgs (realize x tail s) args = some (concrete x get) := by
  induction args generalizing get with
  | nil => cases ok; exact ⟨(fun _ _ bad => nomatch bad),rfl⟩
  | cons a rest ih =>
    obtain ⟨item,found,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases item with
    | pair => contradiction
    | scalar v =>
      cases v with
      | bit => contradiction
      | num t n =>
        simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
          Option.isNone_iff_eq_none] at ok
        split at ok
        · next sig =>
          obtain ⟨_,_,more,bound,ok⟩ := ok
          split at ok
          · next free =>
            obtain ⟨_,_,rfl⟩ := ok
            obtain ⟨live,eq⟩ := ih bound
            have valid : n.eval x < 2^t.bits := h.frame _ _ found
            have fits := (Legacy.profile valid).1
            constructor
            · intro j u get
              dsimp only at get
              split at get
              · cases get; exact valid
              · exact live _ _ get
            · have empty : concrete x more (.slot a.slot) = none := by simp [concrete,free]
              have accepts : a.type.accepts (Datum.word (n.eval x)) = true := by
                rw [sig.2]; exact decide_eq_true fits
              rw [bindArgs,projectField,read found,sig.1]
              simp only [Option.bind_eq_bind,Option.bind_some,Datum.readPath,Item.datum,
                Register.eval,accepts,guard,ite_true,eq,empty,Option.isNone_none,Option.pure_def]
              congr 1
              funext j
              simp only [concrete]
              split <;> rfl
          · obtain ⟨_,bad,_⟩ := ok; contradiction
        · obtain ⟨_,bad,_⟩ := ok; contradiction

end Oath.BIR.Generic.Recursion
