import Oath.BIR.Generic.Roots
import Oath.BIR.Generic.Simulation
import Oath.BIR.Generic.Arrays
import Oath.BIR.Loop

/- A scalar operation uses exactly the two operand positions from the
   scalar bridge. Their arguments can now read the current product or a
   persistent byte array. A store captures all three operands before the
   slot changes, even when the value itself contains an indexed load. -/
namespace Oath.BIR.Generic.Loops
open Scalar Term
set_option backward.match.sparseCases false

def args (a b : α) : Nat → α := fun i => if i = 0 then a else b

mutual
inductive Word where
  | input (i : Nat)
  | field (i : Nat)
  | lit (n : Nat)
  | scalar (op : Scalar.Num) (a b : Word)
  | load (data : Bytes) (index : Word)

inductive Bytes where
  | buffer (i : Nat)
  | fill (value : Word)
  | put (data : Bytes) (index value : Word)
end

inductive Cond where
  | clause (op : Pred)
  | field (i : Nat)
  | scalar (op : Pred) (a b : Word)
  | neg (c : Cond)

mutual
def Word.eval (x : Inputs) (s : BIR.Values) : Word → Nat
  | .input i => x i
  | .field i => (s i).num
  | .lit n => n
  | .scalar op a b => op.eval (args (a.eval x s) (b.eval x s))
  | .load data index => data.eval x s (index.eval x s)

def Bytes.eval (x : Inputs) (s : BIR.Values) : Bytes → Nat → Nat
  | .buffer i => (s i).bytes
  | .fill v => fun _ => v.eval x s
  | .put a i v => storeByte (a.eval x s) (i.eval x s) (v.eval x s)
end

def Cond.eval (x : Inputs) (s : BIR.Values) : Cond → Bool
  | .clause op => op.eval x
  | .field i => (s i).bit
  | .scalar op a b => op.eval (args (a.eval x s) (b.eval x s))
  | .neg c => !c.eval x s

def Cond.invert : Cond → Cond
  | .clause op => .clause op.invert
  | .neg c => c
  | .scalar op a b => .scalar op.invert a b
  | .field i => .neg (.field i)

theorem Cond.invert_eval (c : Cond) : c.invert.eval x s = !c.eval x s := by
  cases c <;> simp only [invert,eval,Pred.invert_eval,Bool.not_not]

-- Only a literal divisor of two enables the unsigned half operation.
def Word.rhs : Word → Scalar.Num
  | .lit n => .lit n
  | _ => .input 1

theorem Word.rhs_eval (a b : Word) :
    b.rhs.eval (args (a.eval x s) (b.eval x s)) = b.eval x s := by cases b <;> rfl

-- Write each argument to its own index. This uses exactly the persistent
-- array expressions used by ordinary stores, including the default word.
def inputWords (i : Nat) : Nat → Bytes
  | 0 => .fill (.lit 0)
  | n+1 => .put (inputWords (i+1) n) (.lit i) (.input i)

def words (x : Inputs) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => x i :: words x (i+1) n

theorem inputWords_read (n : Nat) :
    (inputWords i n).eval x s (i+j) = sliceWord (words x i n) j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => simp [inputWords,Bytes.eval,Word.eval,storeByte,words,sliceWord,Wire.itemAt]
    | succ j =>
      have ne : i+j.succ ≠ i := Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos j))
      rw [inputWords,Bytes.eval,storeByte,Word.eval,Word.eval,ite_eq_right ne,← Nat.add_assoc,Nat.add_right_comm i j 1]
      exact ih (i := i+1) (j := j)

theorem inputWords_eval (x : Inputs) (s : BIR.Values) (n : Nat) :
    (inputWords 0 n).eval x s = sliceWord (words x 0 n) := by
  funext j
  simpa only [Nat.zero_add] using inputWords_read (x := x) (s := s) (i := 0) (j := j) n

theorem words_read (inside : j < n) :
    sliceWord (words x i n) j = x (i+j) := by
  induction n generalizing i j with
  | zero => exact False.elim (Nat.not_lt_zero _ inside)
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change sliceWord (words x (i+1) n) j = _
      rw [ih (Nat.lt_of_succ_lt_succ inside),Nat.add_right_comm,Nat.add_assoc]

inductive Item where
  | num (ty : Ty) (a : Word)
  | bit (b : Cond)
  | bytes (size : Nat) (a : Bytes)
  | flags (size : Nat)

def Item.lift (a b : Word) : Register → Item
  | .num t v => .num t (.scalar v a b)
  | .bit op => .bit (.scalar op a b)

def Item.datum (x : Inputs) (s : BIR.Values) : Item → Datum
  | .num _ e => .word (e.eval x s)
  | .bit c => .word (c.eval x s).toNat
  | .bytes n a => .owned 8 n (a.eval x s)
  | .flags n => .owned 1 n (sliceWord (words x 0 n))

def Item.Valid (x : Inputs) (s : BIR.Values) : Item → Prop
  | .num t e => e.eval x s < 2^t.bits
  | .bit _ => True
  | .bytes n a => n < 2^64 ∧ ∀ i, i < n → a.eval x s i < 2^8
  | .flags n => n < 2^64 ∧ ∀ i, i < n → x i < 2^1

theorem Item.lift_valid (v : Register) (valid : v.Valid (args (a.eval x s) (b.eval x s))) :
    (lift a b v).Valid x s := by cases v <;> exact valid

theorem Item.lift_datum (v : Register) :
    (lift a b v).datum x s = .word (v.eval (args (a.eval x s) (b.eval x s))) := by
  cases v <;> rfl

def indexGuard (i : Word) (n : Nat) (b : Bounds) : Cond :=
  let valid := Pred.lt (.input 0) (.lit n)
  let test := match b with
    | .indexMax max => Pred.both (.le (.input 0) (.lit max)) valid
    | _ => valid
  .scalar test i (.lit 0)

theorem indexGuard_iff (i : Word) (n : Nat) (b : Bounds) :
    (indexGuard i n b).eval x s = true ↔ permits (i.eval x s) b = true ∧ i.eval x s < n := by
  cases b <;> simp [indexGuard,Cond.eval,Pred.eval,Num.eval,args,permits]

mutual
def Word.code (enc : Encoding) (ρ : Vars) (φ : Bindings) : Word → Term
  | .input i => ρ i
  | .field i => (φ i).num
  | .lit n => number enc n
  | .scalar op a b => op.code enc (args (a.code enc ρ φ) (b.code enc ρ φ))
  | .load data index => data.code enc ρ φ ⋆ index.code enc ρ φ

def Bytes.code (enc : Encoding) (ρ : Vars) (φ : Bindings) : Bytes → Term
  | .buffer i => (φ i).bytes
  | .fill v => lam N (shift 1 (v.code enc ρ φ))
  | .put a i v => putTerm (a.code enc ρ φ) (i.code enc ρ φ) (v.code enc ρ φ)
end

deriving instance DecidableEq for Word, Bytes

private theorem sub_args (σ : Vars) (a b : Term) :
    (fun i => sub σ (args a b i)) = args (sub σ a) (sub σ b) := by
  funext i; cases i <;> rfl

theorem Word.sub_code (a : Word) :
    sub σ (a.code enc ρ φ) = a.code enc (fun i => sub σ (ρ i)) (substBindings σ φ) := by
  induction a using Word.rec (motive_2 := fun t =>
    sub σ (t.code enc ρ φ) = t.code enc (fun i => sub σ (ρ i)) (substBindings σ φ)) with
  | lit n => cases enc <;> first | exact sub_numeral n σ | exact sub_compact n
  | _ => simp only [code,Bytes.code,Num.sub_code,sub_args,putTerm,N,sub,sub_shift_one, *] <;> rfl

theorem Bytes.sub_code (a : Bytes) :
    sub σ (a.code enc ρ φ) = a.code enc (fun i => sub σ (ρ i)) (substBindings σ φ) := by
  have h := Word.sub_code (σ := σ) (enc := enc) (ρ := ρ) (φ := φ) (.load a (.lit 0))
  exact (Term.app.inj h).1

namespace Word
open Quoted

-- Follow loads and stores mutually so the pointer check also applies to
-- shared indices, stored words, and earlier versions of a byte array.
mutual
private def same (a b : Word) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .scalar o x y, .scalar p u v =>
      @decidable_of_iff _ _ ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,scalar.inj⟩
        (nextField (o.same p) fun _ => nextField (same x u) fun _ => same y v)
    | .load x i, .load y j => binaryEq load.inj (sameBytes x y) fun _ => same i j
    | _, _ => inferInstance
termination_by structural a

private def sameBytes (a b : Bytes) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a,b with
    | .fill x, .fill y => @decidable_of_iff _ _ ⟨congrArg Bytes.fill,Bytes.fill.inj⟩ (same x y)
    | .put x i y, .put u j v =>
      @decidable_of_iff _ _ ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,Bytes.put.inj⟩
        (nextField (sameBytes x u) fun _ => nextField (same i j) fun _ => same y v)
    | _, _ => inferInstance
termination_by structural a
end

-- Each fill or store binds an index. A read of an earlier array and the
-- fallback of a store can reuse that array at the same binder depth.
-- Different depths must keep distinct entries, even for the same input.
private abbrev Key := Nat × (Word ⊕ Bytes)

private def sameKey : DecidableEq Key :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqSum _ _ same sameBytes)

private def scope (ρ : Vars) (φ : Bindings) : Nat → Vars × Bindings
  | 0 => (ρ,φ)
  | d+1 =>
    let s := scope ρ φ d
    (fun i => shift 1 (s.1 i),substBindings (shift 1 ∘ var) s.2)

def quoteAt (enc : Encoding) (ρ : Vars) (φ : Bindings) (k : Key) : Term :=
  let s := scope ρ φ k.1
  Sum.elim (code enc s.1 s.2) (Bytes.code enc s.1 s.2) k.2

-- Only shift the free inputs and bindings. Shifting a fully quoted
-- operand would traverse every path through its shared arithmetic.
private theorem lifted (v : Word ⊕ Bytes) :
    quoteAt enc ρ φ (d+1,v) = shift 1 (quoteAt enc ρ φ (d,v)) := by
  cases v <;> simp only [quoteAt,scope,Sum.elim,shift,rename_as_sub,sub_code,Bytes.sub_code] <;> rfl

variable (enc : Encoding) (ρ : Vars) (φ : Bindings)

mutual
private def build (d : Nat) (t : Word) (c : Cache (quoteAt enc ρ φ)) :
    Quoted.Result (quoteAt enc ρ φ) (d,.inl t) :=
  save sameKey (d,.inl t) (match (motive := (v : Word) → Build (quoteAt enc ρ φ) (d,.inl v)) t with
    | .input i => fun s => (⟨(scope ρ φ d).1 i,rfl⟩,s)
    | .field i => fun s => (⟨((scope ρ φ d).2 i).num,rfl⟩,s)
    | .lit n => fun s => (⟨number enc n,rfl⟩,s)
    | .scalar op a b => combine (fun x y => op.code enc (args x y)) (build d a) (build d b) rfl
    | .load data i => combine app (buildBytes d data) (build d i) rfl) c
termination_by structural t

private def buildBytes (d : Nat) (t : Bytes) (c : Cache (quoteAt enc ρ φ)) :
    Quoted.Result (quoteAt enc ρ φ) (d,.inr t) :=
  save sameKey (d,.inr t) (match (motive := (v : Bytes) → Build (quoteAt enc ρ φ) (d,.inr v)) t with
    | .buffer i => fun s => (⟨((scope ρ φ d).2 i).bytes,rfl⟩,s)
    | .fill v => unary (lam N) (build (d+1) v) (congrArg (lam N) (lifted (.inl v)))
    | .put a i v => fun s =>
      let (x,s) := buildBytes (d+1) a s
      let (j,s) := build (d+1) i s
      let (y,s) := build (d+1) v s
      (⟨lam N (glob 11 ⋆ N ⋆ (glob 37 ⋆ ♯0 ⋆ j.val) ⋆ y.val ⋆ (x.val ⋆ ♯0)),by
        rw [j.property,y.property,x.property,lifted,lifted,lifted]
        rfl⟩,s)) c
termination_by structural t
end

def memoized : Key → Term
  | (d,.inl v) => (build enc ρ φ d v (fun _ => none)).1.val
  | (d,.inr a) => (buildBytes enc ρ φ d a (fun _ => none)).1.val

@[csimp] theorem quoteAt_cached : quoteAt = memoized := by
  funext enc ρ φ ⟨d,v⟩
  cases v with
  | inl v => exact (build enc ρ φ d v (fun _ => none)).1.property.symm
  | inr a => exact (buildBytes enc ρ φ d a (fun _ => none)).1.property.symm

def cached (v : Word) := quoteAt enc ρ φ (0,.inl v)

@[csimp] theorem code_cached : code = cached := by funext enc ρ φ v; rfl

end Word

def Bytes.cached (enc : Encoding) (ρ : Vars) (φ : Bindings) (a : Bytes) :=
  Word.quoteAt enc ρ φ (0,.inr a)

@[csimp] theorem Bytes.code_cached : Bytes.code = Bytes.cached := by funext enc ρ φ a; rfl

def Cond.code (enc : Encoding) (ρ : Vars) (φ : Bindings) : Cond → Term
  | .clause op => op.code enc ρ
  | .field i => (φ i).bit
  | .scalar op a b => op.code enc (args (a.code enc ρ φ) (b.code enc ρ φ))
  | .neg c => glob 82 ⋆ c.code enc ρ φ

theorem Cond.sub_code (c : Cond) :
    sub σ (c.code enc ρ φ) = c.code enc (fun i => sub σ (ρ i)) (substBindings σ φ) := by
  induction c <;> simp only [code,Pred.sub_code,sub_args,Word.sub_code,sub, *] <;> rfl

-- Neither an array nor an entire loop state can be a scalar result.
abbrev Output := Return Cond Word

def Output.eval (x : Inputs) (s : BIR.Values) : Output → Nat
  | .num a => a.eval x s
  | .bit c => (c.eval x s).toNat

def Output.code (enc : Encoding) (ρ : Vars) (φ : Bindings) : Output → Term
  | .num a => a.code enc ρ φ
  | .bit c => glob 84 ⋆ c.code enc ρ φ

theorem Output.sub_code (v : Output) :
    sub σ (v.code enc ρ φ) = v.code enc (fun i => sub σ (ρ i)) (substBindings σ φ) := by
  cases v <;> simp only [code,Word.sub_code,Cond.sub_code,sub]

variable {D : Defs} {enc : Encoding} {ρ : Vars} {x : Inputs} {s : BIR.Values}
variable (L : Library D) (e : Support D enc) (input : ∀ i, Denotes D (ρ i) (x i)) (read : Reads D φ s)

private theorem args_denote (ha : Denotes D a i) (hb : Denotes D b j) :
    ∀ k, Denotes D (args a b k) (args i j k) := by
  intro k; cases k with | zero => exact ha | succ => exact hb

include L e input read

theorem Word.denotes (a : Word) : Denotes D (a.code enc ρ φ) (a.eval x s) := by
  induction a using Word.rec (motive_2 := fun t =>
      ReadsBytes D (t.code enc ρ φ) (t.eval x s)) with
  | input i => exact input i
  | field i => exact (read i).num
  | buffer i => exact (read i).bytes
  | lit n => exact e.literal n
  | scalar op _ _ u v => exact op.denotes L e (args_denote u v)
  | load _ _ a i => exact (Conv.arg _ i).trans (a _)
  | fill _ v =>
    intro j
    refine (Conv.root .beta).trans ?_
    rw [inst_shift]; exact v
  | put _ _ _ a i v => exact L.put_denotes a i v

theorem Bytes.denotes (a : Bytes) : ReadsBytes D (a.code enc ρ φ) (a.eval x s) := by
  intro i
  exact (Conv.arg _ (e.literal i).symm).trans (Word.denotes L e input read (.load a (.lit i)))

theorem Cond.denotes (c : Cond) : Truth D (c.code enc ρ φ) (c.eval x s) := by
  induction c with
  | clause op => exact op.denotes L e input
  | field i => exact (read i).bit
  | scalar op a b =>
    exact op.denotes L e (args_denote (a.denotes L e input read) (b.denotes L e input read))
  | neg _ ih => exact L.neg ih

theorem Output.denotes (v : Output) : Denotes D (v.code enc ρ φ) (v.eval x s) := by
  cases v with
  | num a => exact a.denotes L e input read
  | bit c => exact L.bit (c.denotes L e input read)

end Oath.BIR.Generic.Loops
