import Oath.Wasm.LLVM.Fallback.Trace

/- The slice loop has an unsigned induction variable, one immutable
   four-byte view and a vector recurrence. Check the actual control
   transfers and replay both guards, including compiler-proved sites. -/
namespace Oath.Wasm.Structural.Complete.Fold
open BIR.Generic (Action Code Datum World Wide point fetch sliceWord)
open BIR (Loc Bounds)
open Heap (successor)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def succ (k : At) := successor k none
def go (k : At) (j : Nat) := successor k (some j)
def next (k : At) (i : Nat) : At := ⟨k.definition,k.block,k.pc+i⟩
def read (p : Code) (k : At) := (fetch p k).map (·.action)
def shape : BIR.Generic.Shape := ⟨32,.slice none⟩
def u64 : BIR.Generic.Integer := ⟨64,false⟩

structure Header where
  len : Nat
  ix : Nat
  cmp : Nat
  body : Nat
  exit : Nat
  index : Nat
  elem : Nat
  bound : Bounds

structure Latch where
  ix : Nat
  one : Nat
  sum : Nat
  bound : Bounds
  unit : Nat

def parseHead (p : Code) (k : At) : Option Header := do
  let .length a .. ← read p k | none
  let .copy (.reg b) .. ← read p (next k 1) | none
  let .branch c y n ← read p (next k 3) | none
  let .guard (.load r _ j _) how ← read p (succ (go k y)) | none
  return ⟨a,b,c,y,n,j,r,how⟩

def parseLatch (p : Code) (k : At) : Option Latch := do
  let .guard (.arithmetic d _ _ i one) how ← read p k | none
  let .literal r _ ← read p (next k 2) | none
  return ⟨i,one,d,how,r⟩

def regular (b : Bounds) := b = .checked ∨ b = .proved
instance (b : Bounds) : Decidable (regular b) := by unfold regular; infer_instance

def Header.test (h : Header) (p : Code) (k : At) :=
  decide (read p k = some (.length h.len 0 (some shape)) ∧
    read p (next k 1) = some (.copy (.reg h.ix) (.slot 5) false) ∧ h.ix ≠ h.len ∧
    read p (next k 2) = some (.binary h.cmp u64 23 h.ix h.len) ∧
    read p (next k 3) = some (.branch h.cmp h.body h.exit))

def Header.access (h : Header) (p : Code) (k : At) :=
  decide (read p k = some (.copy (.reg h.index) (.slot 5) false) ∧
    read p (succ k) = some (.guard (.load h.elem 0 h.index shape) h.bound) ∧ regular h.bound)

def Latch.test (l : Latch) (p : Code) (k root : At) :=
  decide (read p k = some (.guard (.arithmetic l.sum u64 .add l.ix l.one) l.bound) ∧
    regular l.bound ∧ read p (next k 1) = some (.copy (.slot 5) (.reg l.sum) false) ∧
    read p (next k 2) = some (.literal l.unit 0) ∧
    read p (next k 3) = some (.jump root.block) ∧ go k root.block = root)

variable {p : Code} {s u v : Src} {w : World} {h : Header} {l : Latch}
  {k root : At} {i a : Nat} {xs : List Nat}

theorem Visits.join (x : Visits p w s u) (y : Visits p w u v) : Visits p w s v := by
  obtain ⟨_,x⟩ := x
  obtain ⟨_,y⟩ := y
  exact ⟨_,Ground.join x y⟩

theorem tick {op : Action} (atSite : point s = k) (hit : read p k = some op)
    (run : ∀ row : BIR.Generic.Instruction, row.action = op →
      BIR.Generic.execute p w.mode s w.memory row = .tick (.run u) w.memory) :
    Visits p w s u := by
  obtain ⟨row,r,act⟩ := Option.map_eq_some_iff.mp hit
  rw [← atSite] at r
  exact ⟨1,.more .nil (.canonical ((BIR.Generic.tick_iff r w (run row act)).mpr rfl))⟩

def ViewAt (s : Src) (xs : List Nat) := s.frame.get (.slot 0) = some (.slice 32 xs)
def Index (s : Src) (i : Nat) := s.frame.get (.slot 5) = some (.word i)

theorem view (source : ViewAt s xs) (cap : xs.length < 2^64) (w : World) :
    BIR.Generic.view s w.memory 0 (some shape) = some ⟨xs.length,sliceWord xs,none⟩ := by
  unfold ViewAt at source
  simp [BIR.Generic.view,source,shape,cap,guard]

theorem compare (test : h.test p k) (pos : point s = k) (source : ViewAt s xs)
    (index : Index s i) (cap : xs.length < 2^64) (small : i < 2^64) (w : World) :
    ∃ u, Visits p w s u ∧ u.saved = s.saved ∧ Stable 6 s u ∧
      point u = go k (if i < xs.length then h.body else h.exit) := by
  obtain ⟨len,copy,diff,cmp,branch⟩ := of_decide_eq_true test
  let t := BIR.Generic.write s h.len xs.length
  let v := BIR.Generic.write t h.ix i
  let b := (decide (i < xs.length)).toNat
  let z := BIR.Generic.write v h.cmp b
  let dst := if i < xs.length then h.body else h.exit
  have first : Visits p w s t := tick pos len (by
    intro row act; simp only [BIR.Generic.execute,act,view source cap w]; rfl)
  have ix : t.frame.get (.slot 5) = some (.word i) := index
  have second : Visits p w t v := tick (congrArg succ pos) copy (by
    intro row act; simp only [BIR.Generic.execute,act,ix]; rfl)
  have num : BIR.Generic.plain u64 23 i xs.length = some b := by
    simp [BIR.Generic.plain,u64,BIR.Generic.Integer.modulus,BIR.Generic.Integer.value,
      guard,small,cap,b]
  have right : BIR.Generic.word v h.len = some xs.length := by
    simp [BIR.Generic.word,v,t,BIR.Generic.write,BIR.Stack.write,BIR.Frame.write,Ne.symm diff]
  have third : Visits p w v z := tick (congrArg (next · 2) pos) cmp (by
    intro row act
    have left : BIR.Generic.word v h.ix = some i := by
      simp [BIR.Generic.word,v,BIR.Generic.write,BIR.Stack.write,BIR.Frame.write]
    simp [BIR.Generic.execute,act,left,right,num]; rfl)
  have last : Visits p w z (z.goto dst) := tick (congrArg (next · 3) pos) branch (by
    intro row act
    have flag : BIR.Generic.word z h.cmp = some b := by
      simp [BIR.Generic.word,z,BIR.Generic.write,BIR.Stack.write,BIR.Frame.write]
    by_cases lt : i < xs.length <;> simp [BIR.Generic.execute,act,flag,b,dst,lt])
  exact ⟨_,((first.join second).join third).join last,rfl,fun _ _ => rfl,congrArg (go · dst) pos⟩

theorem load (ok : h.access p k) (pos : point s = k) (source : ViewAt s xs)
    (index : Index s i) (cap : xs.length < 2^64) (lt : i < xs.length)
    (fits : sliceWord xs i < 2^32) (w : World) :
    ∃ u, Visits p w s u ∧ u.saved = s.saved ∧ Stable 6 s u ∧
      point u = next k 2 ∧ u.frame.get (.reg h.elem) = some (.word (sliceWord xs i)) := by
  obtain ⟨copy,get,how⟩ := of_decide_eq_true ok
  let t := BIR.Generic.write s h.index i
  have first : Visits p w s t := tick pos copy (by
    intro row act; unfold Index at index; simp only [BIR.Generic.execute,act,index]; rfl)
  have hit : BIR.Generic.operand t 64 h.index = some i :=
    BIR.Generic.operand_iff.mpr ⟨by
      simp [BIR.Generic.word,t,BIR.Generic.write,BIR.Stack.write,BIR.Frame.write],Nat.lt_trans lt cap⟩
  let z := BIR.Generic.write t h.elem (sliceWord xs i)
  have done : Visits p w t z := tick (congrArg succ pos) get (by
    intro row act
    have v := view (s := t) source cap w
    rcases how with eq|eq <;> simp [BIR.Generic.execute,act,eq,BIR.Generic.checked,
      BIR.Generic.checked.resolve,BIR.Generic.Check.eval,v,hit,BIR.Generic.readAt,lt,
      show shape.width = 32 from rfl,guard,fits] <;> rfl)
  refine ⟨z,first.join done,rfl,fun _ _ => rfl,congrArg (next · 2) pos,?_⟩
  simp [z,BIR.Generic.write,BIR.Stack.write,BIR.Frame.write]

theorem plusOne (fits : i+1 < 2^64) : BIR.Generic.calculate u64 .add i 1 = .ok (i+1) := by
  have bound : u64.fits (↑(i+1 : Nat)) :=
    decide_eq_true (And.intro (Int.natCast_nonneg _) (Int.ofNat_lt.mpr fits))
  simp only [BIR.Generic.calculate,show u64.value i = ↑i from rfl,show u64.value 1 = ↑(1:Nat) from rfl,
    ← Int.natCast_add,bound,ite_true,BIR.Generic.Integer.encode_nat,
    Nat.mod_eq_of_lt (show i+1 < u64.modulus from fits)]

theorem checkedAdd (how : regular l.bound)
    (index : s.frame.get (.reg l.ix) = some (.word i))
    (one : s.frame.get (.reg l.one) = some (.word 1)) (fits : i+1 < 2^64) (w : World) :
    ∀ row : BIR.Generic.Instruction,
      row.action = .guard (.arithmetic l.sum u64 .add l.ix l.one) l.bound →
      BIR.Generic.execute p w.mode s w.memory row =
        .tick (.run (BIR.Generic.write s l.sum (i+1))) w.memory := by
  intro row act
  have cap : i < u64.modulus := Nat.lt_trans (Nat.lt_succ_self _) fits
  have ev : (BIR.Generic.Check.arithmetic l.sum u64 .add l.ix l.one).eval s w.memory =
      some (.ok (BIR.Generic.write s l.sum (i+1),w.memory)) := by
    simp only [BIR.Generic.Check.eval,BIR.Generic.word,index,one,bind,Option.bind,Datum.asWord,pure,
      guard,ite_eq_left (And.intro cap (by decide : 1 < u64.modulus)),plusOne fits]
    rfl
  rcases how with eq|eq <;> simp only [BIR.Generic.execute,act,eq,BIR.Generic.checked,
    BIR.Generic.checked.resolve,ev]

theorem increment (test : l.test p k root) (pos : point s = k)
    (index : s.frame.get (.reg l.ix) = some (.word i))
    (one : s.frame.get (.reg l.one) = some (.word 1)) (fits : i+1 < 2^64) (w : World) :
    ∃ u, Visits p w s u ∧ u.saved = s.saved ∧ Stable 5 s u ∧ point u = root ∧ Index u (i+1) := by
  obtain ⟨add,how,copy,lit,jump,back⟩ := of_decide_eq_true test
  let t := BIR.Generic.write s l.sum (i+1)
  let v := t.write (.slot 5) (.word (i+1))
  let z := BIR.Generic.write v l.unit 0
  have first : Visits p w s t := tick pos add (checkedAdd how index one fits w)
  have second : Visits p w t v := tick (congrArg succ pos) copy (by
    intro row act
    have readSum : t.frame.get (.reg l.sum) = some (.word (i+1)) := by
      simp [t,BIR.Generic.write,BIR.Stack.write,BIR.Frame.write]
    simp only [BIR.Generic.execute,act,readSum]; rfl)
  have third : Visits p w v z := tick (congrArg (next · 2) pos) lit (by
    intro row act; simp only [BIR.Generic.execute,act]; rfl)
  have last : Visits p w z (z.goto root.block) := tick (congrArg (next · 3) pos) jump (by
    intro row act; simp only [BIR.Generic.execute,act])
  refine ⟨_,((first.join second).join third).join last,rfl,?_,(congrArg (go · root.block) pos).trans back,?_⟩
  · intro j lt
    exact unchanged (s := t) (i := .slot 5) (kill := none) (v := .word (i+1))
      (by decide : writable 5 (.slot 5) = true) rfl j lt
  · change v.frame.get (.slot 5) = some (.word (i+1))
    simp [v,BIR.Stack.write,BIR.Frame.write]

end Oath.Wasm.Structural.Complete.Fold
