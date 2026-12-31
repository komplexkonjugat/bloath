import Oath.Source.Aggregate.Operations

/- The compiler's bounds flag supplies no premise. Facts name immutable
   versions. In particular a length comparison does not survive a push
   or truncation on the same slot. A successful slice read leaves room
   for the binary search successor, even without a midpoint invariant. -/
namespace Oath.Source.Aggregate
open BIR.Generic (Datum Integer)
set_option backward.match.sparseCases false

inductive Fact where
  | test (v : Value)
  | room (v : Value)
  | capacity (a : Value) (w n : Nat)
  deriving DecidableEq

abbrev Facts := List Fact

def TrueAt (x : Inputs) : Fact → Prop
  | .test v => v.eval x = .word 1
  | .room v => ∀ j, v.eval x = .word j → j+1 < 2^64
  | .capacity a w n => size (.vec w) (a.eval x) = some n

def Holds (x : Inputs) (fs : Facts) := ∀ f ∈ fs, TrueAt x f

theorem Holds.add (h : Holds x fs) (a : TrueAt x f) : Holds x (f::fs) := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact a
  · exact h g m

theorem applied (ok : (apply op vs).eval x = v) (notOther : v ≠ .other []) :
    op.run (vs.map (Value.eval x)) = some (.ok v) := by
  rw [apply,Value.eval,spine_eval,elements] at ok
  cases h : op.run (vs.map (Value.eval x)) with
  | none => rw [h] at ok; exact False.elim (notOther ok.symm)
  | some e =>
    rw [h] at ok
    cases e with
    | ok => rw [← ok]; rfl
    | error => exact False.elim (notOther ok.symm)

def below (n : Nat) : Value → Bool
  | .word j => j < n
  | .app (.calc (.binary _ .land)) (.cons _ (.cons (.word mask) .nil)) => mask < n
  | _ => false

theorem below_sound (h : below n v = true) (ev : v.eval x = .word j) : j < n := by
  unfold below at h
  split at h
  · cases ev; exact of_decide_eq_true h
  · next t a mask =>
    have run := applied (op := .calc (.binary t .land)) (vs := [a,.word mask]) ev (by intro e; contradiction)
    obtain ⟨l,_,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨r,rr,done⟩ := Option.bind_eq_some_iff.mp rest
    have e : Datum.word mask = .word r := (bits_word rr).1
    cases e; cases done
    exact Nat.lt_of_le_of_lt (BIR.Generic.Safety.mask_le t.bits l mask).2 (of_decide_eq_true h)
  · contradiction

def less (a b : Value) := apply (.calc (.binary ⟨64,false⟩ .lt)) [a,b]

theorem less_sound (h : (less a b).eval x = .word 1) (ha : a.eval x = .word j) (hb : b.eval x = .word n) :
    j < n := by
  have run := applied h (by intro e; contradiction)
  obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨r,hr,done⟩ := Option.bind_eq_some_iff.mp rest
  cases ha.symm.trans (bits_word hl).1
  cases hb.symm.trans (bits_word hr).1
  simp [Scalar.Op.run,Scalar.Pure.apply,BIR.Generic.Integer.value,Except.map] at done
  exact done

def bounded (fs : Facts) (seq : Sequence) (a i : Value) : Bool :=
  decide (Fact.test (less i (apply (.length seq) [a])) ∈ fs) ||
  match seq with
  | .array ⟨_,.owned n⟩ => below n i
  | .array ⟨_,.slice (some n)⟩ => below n i || decide (Fact.test (less i (.word n)) ∈ fs)
  | .vec w => fs.any fun
    | .capacity v t n => decide (v = a ∧ t = w) && below n i
    | _ => false
  | _ => false

theorem bounded_sound (hs : Holds x fs) (ok : bounded fs seq a i = true)
    (len : size seq (a.eval x) = some n) (ix : bits (i.eval x) 64 = some j) : j < n := by
  have ev := (bits_word ix).1
  rcases Bool.or_eq_true_iff.mp ok with test|static
  · have h := hs _ (of_decide_eq_true test)
    apply less_sound h ev
    apply apply_eval
    change (do return Except.ok (Datum.word (← size seq (a.eval x)))) = _
    rw [len]; rfl
  · split at static
    · rename_i w k
      cases e : a.eval x <;> rw [e] at len <;> try contradiction
      obtain ⟨_,g,s⟩ := Option.bind_eq_some_iff.mp len
      obtain ⟨_,rfl,_⟩ := guarded g
      cases s
      exact below_sound static ev
    · cases e : a.eval x <;> rw [e] at len <;> try contradiction
      obtain ⟨_,g,s⟩ := Option.bind_eq_some_iff.mp len
      obtain ⟨_,ext,_⟩ := guarded g
      rcases ext with impossible|ext
      · contradiction
      cases ext; cases s
      rcases Bool.or_eq_true_iff.mp static with small|test
      · exact below_sound small ev
      · exact less_sound (hs _ (of_decide_eq_true test)) ev rfl
    · obtain ⟨f,m,yes⟩ := List.any_eq_true.mp static
      cases f <;> try contradiction
      obtain ⟨same,lt⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true same
      cases Option.some.inj (len.symm.trans (hs _ m))
      exact below_sound lt ev
    · contradiction

def remember (fs : Facts) (op : Op) (vs : List Value) : Facts :=
  let v := apply op vs
  match op,vs with
  | .read (.array ⟨_,.slice _⟩),[_,i] => .room i :: fs
  | .filled _ w,[.word n,_] => .capacity v w n :: fs
  | .write (.vec w),[a,_,_] =>
    let extra := fs.filterMap fun
      | .capacity b t n => if a = b ∧ w = t then some (Fact.capacity v w n) else none
      | _ => none
    extra ++ fs
  | _,_ => fs

theorem remember_sound (hs : Holds x fs) {op : Op} (run : op.run (vs.map (Value.eval x)) = some (.ok v)) :
    Holds x (remember fs op vs) := by
  have ev := apply_eval run
  unfold remember
  dsimp only
  split
  · next w ext a i =>
    apply hs.add
    intro j ij
    obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨k,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    cases ij.symm.trans (bits_word ix).1
    have lt : j < n := by
      by_cases h : n ≤ j
      · simp [h] at done
      · exact Nat.lt_of_not_ge h
    cases e : a.eval x <;> rw [e] at len <;> try contradiction
    obtain ⟨_,g,s⟩ := Option.bind_eq_some_iff.mp len
    cases s
    exact Nat.lt_of_le_of_lt lt (guarded g).2.2
  · next _ w n b =>
    apply hs.add
    simp only [TrueAt,ev]
    obtain ⟨k,h,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨e,lt⟩ := bits_word h
    cases e; cases done
    change (do guard (_ = _ ∧ _ < 2^64); return _) = some _
    simp [guard,lt]
  · next w a i b =>
    intro f m
    rcases List.mem_append.mp m with mem|mem
    · obtain ⟨g,found,h⟩ := List.mem_filterMap.mp mem
      cases g <;> simp only at h <;> try contradiction
      split at h <;> try contradiction
      rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases h
      obtain ⟨xs,he,lt⟩ := size_vec (hs _ found)
      simp only [TrueAt,ev]
      change setAt (.vec w) (a.eval x) (i.eval x) (b.eval x) = _ at run
      rw [he] at run
      obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
      split at done <;> cases done
      change (do guard (_ = _ ∧ _ < 2^64); return _) = some _
      simp [guard,lt]
    · exact hs _ mem
  · exact hs

-- A true unsigned comparison supplies the upper bound even when the
-- right operand is an arbitrary value and no read has yet succeeded.
def hasRoom (fs : Facts) (i : Value) : Bool :=
  fs.any fun
    | .room v | .test (.app (.calc (.binary ⟨64,false⟩ .lt)) (.cons v (.cons _ .nil))) =>
      decide (i = v)
    | _ => false

theorem room_sound (hs : Holds x fs) (ok : hasRoom fs i = true) : TrueAt x (.room i) := by
  obtain ⟨f,mem,h⟩ := List.any_eq_true.mp ok
  have fact := hs f mem
  split at h
  · cases of_decide_eq_true h; exact fact
  · next a b =>
    cases of_decide_eq_true h
    intro j ev
    have cmp : (less i b).eval x = .word 1 := fact
    have run := applied cmp (by intro e; contradiction)
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨word,lt⟩ := bits_word read
    exact Nat.lt_of_le_of_lt (less_sound cmp ev word) lt
  · contradiction

-- Only identity substitutions keep a room fact under the same name.
-- Recompute this set both on entry and at every back edge.
def carry (env : Env) (fs : Facts) : Facts :=
  env.filterMap fun (i,_) =>
    if env.lookup i = some (.input i) ∧ hasRoom fs (.input i) = true then
      some (.room (.input i))
    else none

theorem Holds.carry (hs : Holds x fs) (env : Env) :
    Holds (substitute x env) (Aggregate.carry env fs) := by
  intro f m
  obtain ⟨⟨i,_⟩,_,hit⟩ := List.mem_filterMap.mp m
  dsimp only at hit
  split at hit <;> try contradiction
  next ok =>
    cases hit
    intro n val
    simp only [Value.eval,substitute,ok.1] at val
    exact room_sound hs ok.2 n val

def justified (fs : Facts) : Op → List Value → Bool
  | .read seq,[a,i] | .write seq,[a,i,_] => bounded fs seq a i
  | .calc (.checked t .shl),[_,i] | .calc (.checked t .shr),[_,i] => below t.bits i
  | .calc (.checked t .div),[_,.word n] | .calc (.checked t .rem),[_,.word n] =>
    decide (0 < n ∧ n+1 < t.modulus)
  | .calc (.checked t .add),[i,.word 1] => decide (t = ⟨64,false⟩ ∧ hasRoom fs i = true)
  | _,_ => false

private theorem room_add {width n k : Nat} (lt : n + 1 < 2 ^ width) :
    (Scalar.Op.checked ⟨width,false⟩ .add).run n 1 ≠ .error k := by
  have fit : (Integer.mk width false).fits ((n : Int)+1) = true := by
    change decide (0 ≤ (n : Int)+1 ∧ (n : Int)+1 < ↑(2^width : Nat)) = true
    exact decide_eq_true ⟨Int.add_nonneg (Int.natCast_nonneg _) (by decide),Int.ofNat_lt.mpr lt⟩
  simp [Scalar.Op.run,Scalar.arithmetic,Integer.value,fit]

theorem justified_sound (hs : Holds x fs) {op : Op} (ok : justified fs op vs = true) :
    ∀ k, op.run (vs.map (Value.eval x)) ≠ some (.error k) := by
  intro k bad
  unfold justified at ok
  split at ok
  · obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨j,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    have lt := bounded_sound hs ok len ix
    simp only [Nat.not_le.mpr lt,ite_false] at done
    split at done <;> simp [Option.bind_eq_some_iff] at done
  · obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨j,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    have lt := bounded_sound hs ok len ix
    split at done <;> simp [Option.bind_eq_some_iff,Nat.not_le.mpr lt] at done
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨_,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    simp [Scalar.Op.run,Scalar.arithmetic,below_sound ok (bits_word ix).1,Except.map] at done
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨_,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    simp [Scalar.Op.run,Scalar.arithmetic,below_sound ok (bits_word ix).1,Except.map] at done
  · next t _ n =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨_,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    cases (bits_word ix).1
    obtain ⟨pos,lt⟩ := of_decide_eq_true ok
    have ne : n ≠ t.modulus - 1 := Nat.ne_of_lt (Nat.lt_sub_of_add_lt lt)
    simp [Scalar.Op.run,Scalar.arithmetic,Nat.ne_of_gt pos,ne,Except.map] at done
  · next t _ n =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨_,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    cases (bits_word ix).1
    obtain ⟨pos,lt⟩ := of_decide_eq_true ok
    have ne : n ≠ t.modulus - 1 := Nat.ne_of_lt (Nat.lt_sub_of_add_lt lt)
    simp [Scalar.Op.run,Scalar.arithmetic,Nat.ne_of_gt pos,ne,Except.map] at done
  · obtain ⟨rfl,mem⟩ := of_decide_eq_true ok
    obtain ⟨n,left,rest⟩ := Option.bind_eq_some_iff.mp bad
    obtain ⟨_,ix,done⟩ := Option.bind_eq_some_iff.mp rest
    cases (bits_word ix).1
    have lt := room_sound hs mem n (bits_word left).1
    change some (Except.map Datum.word ((Scalar.Op.checked ⟨64,false⟩ .add).run n 1)) = _ at done
    cases e : (Scalar.Op.checked ⟨64,false⟩ .add).run n 1 with
    | ok => rw [e] at done; cases done
    | error => exact room_add lt e
  · contradiction

end Oath.Source.Aggregate
