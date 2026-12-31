import Oath.Source.Aggregate.Wiring

namespace Oath.Source.Aggregate
open BIR.Generic
set_option backward.match.sparseCases false

abbrev Reads (s : BIR.Generic.State) (ls : List BIR.Loc) (args : List Datum) :=
  ls.map s.frame.get = args.map some

def storeResult (s : BIR.Generic.State) (m : Memory) (d : BIR.Loc) (v : Datum) :=
  (s.write d v,m)

def answer (s : BIR.Generic.State) (m : Memory) (o : BIR.Origin) (d : BIR.Loc) :
    Except Nat Datum → Packets.Op (.run s)
  | .error k => finish s m (.trap k o)
  | .ok v => .tick (.run (s.write d v)) m

theorem checked_step {c : BIR.Generic.Check}
    (ok : c.eval s m = some (out.map (storeResult s m d)))
    (safe : inf = true → ∀ k, out ≠ .error k) (o) :
    checked s m o c (if inf then .proved else .checked) = answer s m o d out := by
  cases out with
  | ok v => cases inf <;> simp [checked,checked.resolve,ok,Except.map,storeResult,answer]
  | error k =>
    cases inf
    · simp only [checked,checked.resolve,ok,Except.map,answer,reduceCtorEq,ite_false]
    · exact False.elim (safe rfl k rfl)

theorem guarded {p : Prop} [Decidable p] (h : (guard p : Option Unit) = some x) : p := by
  unfold guard at h
  split at h <;> first | assumption | contradiction

theorem bits_word (h : bits a w = some b) : a = .word b ∧ b < 2^w := by
  cases a <;> try contradiction
  obtain ⟨_,le,h⟩ := Option.bind_eq_some_iff.mp h
  cases h; exact ⟨rfl,guarded le⟩

theorem operand_read {s : BIR.Generic.State} (h : s.frame.get (.reg i) = some v) :
    operand s w i = bits v w := by
  cases v <;> simp [operand,word,h,bits]

private theorem size_owned (h : size (.array t) a = some n) :
    (∃ w xs, t = ⟨w,.owned n⟩ ∧ a = .owned w n xs ∧ n < 2^64) ∨
    (∃ w xs ext, t = ⟨w,.slice ext⟩ ∧ a = .slice w xs ∧ n = xs.length ∧
      (ext = none ∨ ext = some n) ∧ n < 2^64) := by
  rcases t with ⟨w,st⟩
  cases st <;> cases a <;> try contradiction
  all_goals
    obtain ⟨_,g,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
  · obtain ⟨rfl,rfl,lt⟩ := guarded g
    exact .inl ⟨_,_,rfl,rfl,lt⟩
  · obtain ⟨rfl,ext,lt⟩ := guarded g
    exact .inr ⟨_,_,_,rfl,rfl,rfl,ext,lt⟩

theorem array_length {s : BIR.Generic.State} (get : s.frame.get (.slot j) = some a)
    (h : size (.array t) a = some n) (m) : ∃ v, view s m j (some t) = some v ∧ v.size = n := by
  rcases size_owned h with ⟨w,xs,rfl,rfl,lt⟩ | ⟨w,xs,ext,rfl,rfl,rfl,he,lt⟩
  · simp [view,get,guard,lt]
  · rcases he with rfl|rfl <;> simp [view,get,guard,lt]

theorem array_read {s : BIR.Generic.State} (get : s.frame.get (.slot j) = some a)
    (ix : s.frame.get (.reg i) = some v) (run : getAt (.array t) a v = some out) (m d) :
    (BIR.Generic.Check.load d j i t).eval s m = some (out.map (storeResult s m (.reg d))) := by
  obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨k,read,done⟩ := Option.bind_eq_some_iff.mp rest
  rcases size_owned len with ⟨w,xs,rfl,rfl,lt⟩ | ⟨w,xs,ext,rfl,rfl,rfl,he,lt⟩
  · by_cases bound : k < n
    · simp [Nat.not_le.mpr bound,Option.bind_eq_some_iff] at done
      obtain ⟨⟨_,h⟩,rfl⟩ := done
      have small := guarded h
      simp [BIR.Generic.Check.eval,view,get,operand_read ix,read,lt,readAt,guard,bound,small]
      rfl
    · simp [Nat.le_of_not_lt bound] at done
      subst out
      simp [BIR.Generic.Check.eval,view,get,operand_read ix,read,lt,readAt,guard,bound]
      rfl
  · by_cases bound : k < xs.length
    · simp [Nat.not_le.mpr bound,Option.bind_eq_some_iff] at done
      obtain ⟨⟨_,h⟩,rfl⟩ := done
      have small := guarded h
      rcases he with rfl|rfl <;>
        simp [BIR.Generic.Check.eval,view,get,operand_read ix,read,lt,readAt,guard,bound,small] <;> rfl
    · simp [Nat.le_of_not_lt bound] at done
      subst out
      rcases he with rfl|rfl <;>
        simp [BIR.Generic.Check.eval,view,get,operand_read ix,read,lt,readAt,guard,bound] <;> rfl

theorem array_write {s : BIR.Generic.State} (get : s.frame.get (.slot j) = some a)
    (ix : s.frame.get (.reg i) = some v) (src : s.frame.get (.reg r) = some b)
    (run : setAt (.array t) a v b = some out) (m) :
    (BIR.Generic.Check.store j i r t).eval s m = some (out.map (storeResult s m (.slot j))) := by
  obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨k,read,done⟩ := Option.bind_eq_some_iff.mp rest
  rcases size_owned len with ⟨w,xs,rfl,rfl,lt⟩ | ⟨w,xs,ext,rfl,rfl,rfl,he,lt⟩
  · obtain ⟨u,value,done⟩ := Option.bind_eq_some_iff.mp done
    by_cases bound : k < n
    · simp [Nat.not_le.mpr bound] at done
      subst out
      simp [BIR.Generic.Check.eval,view,get,operand_read ix,read,operand_read src,value,lt,guard,bound]
      rfl
    · simp [Nat.le_of_not_lt bound] at done
      subst out
      simp [BIR.Generic.Check.eval,view,get,operand_read ix,read,operand_read src,value,lt,guard,bound]
      rfl
  · contradiction

theorem size_vec (h : size (.vec w) a = some n) :
    ∃ xs, a = .buffer (.word w) n xs ∧ n < 2^64 := by
  cases a <;> try contradiction
  rename_i kind _ _
  cases kind <;> try contradiction
  obtain ⟨_,g,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨rfl,lt⟩ := guarded g
  exact ⟨_,rfl,lt⟩

theorem vec_read {s : BIR.Generic.State} (get : s.frame.get (.slot j) = some a)
    (ix : s.frame.get (.reg i) = some v) (run : getAt (.vec w) a v = some out) (m d) :
    (BIR.Generic.Check.bufGet d j i w).eval s m = some (out.map (storeResult s m (.reg d))) := by
  obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨k,read,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨xs,rfl,lt⟩ := size_vec len
  by_cases bound : k < n
  · simp [Nat.not_le.mpr bound,Option.bind_eq_some_iff] at done
    obtain ⟨u,b,rfl⟩ := done
    obtain ⟨e,small⟩ := bits_word b
    simp [BIR.Generic.Check.eval,bufferView,get,operand_read ix,read,lt,guard,bound,e,small]
    rfl
  · simp [Nat.le_of_not_lt bound] at done
    subst out
    simp [BIR.Generic.Check.eval,bufferView,get,operand_read ix,read,lt,guard,bound]
    rfl

theorem vec_write {s : BIR.Generic.State} (get : s.frame.get (.slot j) = some a)
    (ix : s.frame.get (.reg i) = some v) (src : s.frame.get (.reg r) = some b)
    (run : setAt (.vec w) a v b = some out) (m) :
    (BIR.Generic.Check.bufSet j i r w).eval s m = some (out.map (storeResult s m (.slot j))) := by
  obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨k,read,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨xs,rfl,lt⟩ := size_vec len
  obtain ⟨u,value,done⟩ := Option.bind_eq_some_iff.mp done
  by_cases bound : k < n
  · simp [Nat.not_le.mpr bound] at done
    subst out
    simp [BIR.Generic.Check.eval,bufferView,get,operand_read ix,read,operand_read src,value,lt,guard,bound]
    rfl
  · simp [Nat.le_of_not_lt bound] at done
    subst out
    simp [BIR.Generic.Check.eval,bufferView,get,operand_read ix,read,operand_read src,value,lt,guard,bound]
    rfl

theorem text_read {s : BIR.Generic.State} (get : s.frame.get (.reg j) = some a) :
    text s j = string a := by
  cases a <;> simp [text,get,string,guard]
  split <;> rfl

theorem byte_read {s : BIR.Generic.State} (get : s.frame.get (.reg j) = some a)
    (ix : s.frame.get (.reg i) = some v) (run : getAt .text a v = some out) (m d) :
    (BIR.Generic.Check.strByte d j i).eval s m = some (out.map (storeResult s m (.reg d))) := by
  obtain ⟨n,len,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨k,read,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨xs,val,rfl⟩ := Option.map_eq_some_iff.mp (show (string a).map List.length = some n from len)
  simp only [BIR.Generic.Check.eval,text_read get,val,operand_read ix,read,bind,Option.bind_some]
  cases a <;> try contradiction
  rename_i data
  simp [string] at val
  obtain ⟨_,rfl⟩ := val
  by_cases bound : k < data.length
  · simp [Nat.not_le.mpr bound] at done
    subst out
    rw [ite_eq_left bound]; rfl
  · simp [Nat.le_of_not_lt bound] at done
    subst out
    rw [ite_eq_right bound]; rfl

end Oath.Source.Aggregate
