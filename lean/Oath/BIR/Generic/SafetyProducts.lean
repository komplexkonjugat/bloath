import Oath.BIR.Generic.SafetySimd

/- Flat products of words carry a separate interval for each field.
   The nominal declaration and active variant form part of the fact.
   Reads cannot change either; replacement kills the old root facts. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

variable {a b : Facts} {s : State} {w : World} {z : Interval} {i : Instruction}

def Facts.field (a : Facts) (x : Loc) (f : Form) (j : Nat) : Cell := do
  let .fields form is ← a.data x | none
  guard (form = f)
  Wire.itemAt is j

theorem Holds.field (h : Holds a s m) (get : a.field x f j = some z) :
    ∃ n, projectField s x [(f,j)] = some (.word n) ∧ z.Mem n := by
  obtain ⟨i,hit,rest⟩ := Option.bind_eq_some_iff.mp get
  cases i <;> try contradiction
  obtain ⟨_,eq,atIndex⟩ := Option.bind_eq_some_iff.mp rest
  cases passed eq
  obtain ⟨_,read,xs,rfl,pairs⟩ := h.values _ _ hit
  obtain ⟨n,value,live⟩ := paired_item pairs atIndex
  exact ⟨n,by simp [projectField,read,Datum.readPath,Form.unpack_pack,value],live⟩

def replaceField (a : Facts) (slot r : Nat) (f : Form) (j : Nat) (take : Bool) : Option Facts := do
  let .fields form is ← a.data (.slot slot) | none
  guard (form = f)
  guard (Wire.itemAt is j).isSome
  let val ← a.base.get (.reg r)
  return a.put ⟨.slot slot,if take then some (.reg r) else none,none⟩ (.fields f (is.set j val))

theorem replaceField_sound (h : Holds a s w.memory) (hit : fetch p (point s) = some i)
    (act : i.action = .update slot r [(f,j)] take) (ok : replaceField a slot r f j take = some b) :
    Next p s w b := by
  obtain ⟨info,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases info <;> try contradiction
  next form is =>
    obtain ⟨_,eq,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := passed eq
    obtain ⟨_,idx,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z,src,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,read,xs,rfl,pairs⟩ := h.values _ _ get
    obtain ⟨_,idx⟩ := Option.isSome_iff_exists.mp (passed idx)
    obtain ⟨_,field,_⟩ := paired_item pairs idx
    have live := h.sat.live _ _ src
    obtain ⟨values,same⟩ := paired_set pairs live.2 j
    let new := form.pack ((xs.set j (raw w.memory s (.reg r))).map Datum.word)
    have val : Info.Holds new (.fields form (is.set j z)) := ⟨_,rfl,values⟩
    refine written (w := ⟨.slot slot,if take then some (.reg r) else none,none⟩)
      hit (by rw [act]; rfl) ?_ (h.put val rfl (fun _ bad => nomatch bad))
    simp [execute,act,updateField,read,live.1,Datum.writePath,Form.unpack_pack,field,new,same,Write.set]

def Facts.readField (a : Facts) (d : Nat) (x : Loc) (f : Form) (j : Nat) (z : Interval) : Option Facts := do
  let v ← a.field x f j
  guard (v.within z)
  return a.setWord {dst := .reg d} z

theorem readField_sound (h : Holds a s w.memory) (hit : fetch p (point s) = some i)
    (ordinary : i.action.floating = false)
    (run : ∀ n, projectField s x [(f,j)] = some (.word n) →
       execute p w.mode s w.memory i = .tick (.run (write s d n)) w.memory)
    (ok : a.readField d x f j z = some b) : Next p s w b := by
  obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,sub,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨n,read,mem⟩ := h.field get
  exact written (w := {dst := .reg d}) (v := .word n) hit ordinary (run n read)
    (h.setWord (Interval.weaken mem (passed sub)) (fun _ _ bad => nomatch bad) (fun _ bad => nomatch bad))

theorem array_words (pairs : Paired Interval.Mem is xs)
    (fits : is.all (fun z => decide (z.hi < 2^width))) :
    arrayData (some width) (xs.map Datum.word) = some (.owned width xs.length (sliceWord xs)) ∧
      ∀ x ∈ xs, x < 2^width := by
  have small : ∀ x ∈ xs, x < 2^width := by
    induction pairs with
    | nil => exact fun _ bad => nomatch bad
    | cons rel _ ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp fits
      intro x mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact Nat.lt_of_le_of_lt rel.2 (of_decide_eq_true head)
      · exact ih tail _ later
  have words (vs : List Nat) : (vs.map Datum.word).mapM Datum.asWord = some vs := by
    induction vs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  refine ⟨?_,small⟩
  have all := List.all_eq_true.mpr (fun x mem => decide_eq_true (small x mem))
  simp only [arrayData,words,Option.bind_eq_bind,Option.bind_some,guard,all,ite_true]
  rfl

def mirror (dst src : Loc) (take : Bool) : Option Witness :=
  match dst,src,take with
  | .reg d,.slot x,false => some (.copy d (.slot x))
  | _,_,_ => none

def tagSource (a : Facts) (x : Nat) : Loc :=
  match a.last with
  | some (.copy r (.slot slot)) => if x = r then .slot slot else .reg x
  | _ => .reg x

theorem Holds.tagSource (h : Holds a s m) (x : Nat) :
    s.frame.get (Safety.tagSource a x) = s.frame.get (.reg x) := by
  unfold Safety.tagSource
  split
  · next r slot get =>
    split
    · next eq => subst r; exact (h.witness _ get).symm
    · rfl
  · rfl

def tagStep (a : Facts) (d width decl x : Nat) (z : Interval) : Option Facts := do
  let .sum id arms ← a.data (.reg x) | none
  guard (id = decl ∧ arms.length ≤ 2^width ∧ (full ⟨width,false⟩).within z)
  -- The arm can read the register directly or project from the slot
  -- just copied into it. Writing the tag must preserve both locations.
  guard (tagSource a x ≠ .reg d ∧ Loc.reg x ≠ .reg d)
  return a.setWord {dst := .reg d} z (some (.tag d (tagSource a x) decl x))

theorem tagStep_sound (h : Holds a s w.memory) (hit : fetch p (point s) = some i)
    (act : i.action = .enumTag d width decl x) (ok : tagStep a d width decl x z = some b) :
    Next p s w b := by
  obtain ⟨info,get,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases info <;> try contradiction
  next id arms =>
    obtain ⟨_,range,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,ne,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨rfl,size,sub⟩ := passed range
    obtain ⟨_,read,k,is,xs,arm,rfl,_⟩ := h.values _ _ get
    have bound {as : List (List Interval)} {j : Nat} (found : Wire.itemAt as j = some is) : j < as.length := by
      induction as generalizing j with
      | nil => contradiction
      | cons _ _ ih =>
        cases j with
        | zero => exact Nat.zero_lt_succ _
        | succ j => exact Nat.succ_lt_succ (ih found)
    have lt := Nat.lt_of_lt_of_le (bound arm) size
    have val := Interval.weaken (full_mem (t := ⟨width,false⟩) lt) sub
    refine written (w := {dst := .reg d}) (v := .word k) hit (by rw [act]; rfl) ?_
      (h.setWord val (fun _ _ bad => nomatch bad) ?_)
    · simp [execute,act,readTag,read,guard,lt,write,Write.set]
    · intro k' e
      cases e
      obtain ⟨slot,reg⟩ := passed ne
      refine ⟨k,xs.map Datum.word,by simp [word,Write.apply,Write.set,Stack.write,Frame.write],?_,?_⟩
      · exact (assign_frame s _ _ _ slot).1.trans ((h.tagSource x).trans read)
      · exact (assign_frame s _ _ _ reg).1.trans
          ((h.tagSource x).symm.trans (assign_frame s _ _ _ slot).1.symm)

def products (a : Facts) (z : Interval) : Action → Option Facts
  | .make d f rs => do
    let is ← a.readWords rs
    return a.put {dst := .reg d} (.fields f is)
  | .array d (some width) rs => do
    let is ← a.readWords rs
    guard (is.all fun i => decide (i.hi < 2^width))
    return a.put {dst := .reg d} (.array width is)
  | .copy d x take => do
    let i ← a.data x
    return a.put ⟨d,if take then some x else none,none⟩ i (mirror d x take)
  | .extract d src [(f,j)] => a.readField d src f j z
  | .variantRead d id src k j _ => a.readField d src (.variant id k) j z
  | .update slot src [(f,j)] take => replaceField a slot src f j take
  | .enumTag d width decl x => tagStep a d width decl x z
  | _ => none

theorem products_sound (h : Holds a s w.memory) (hit : fetch p (point s) = some i)
    (ok : products a z i.action = some b) : Next p s w b := by
  unfold products at ok
  split at ok
  · next d f rs act =>
    obtain ⟨is,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨xs,read,pairs⟩ := h.readWords get
    have val : Info.Holds (f.pack (xs.map Datum.word)) (.fields f is) := ⟨xs,rfl,pairs⟩
    refine written (w := {dst := .reg d}) hit (by rw [act]; rfl) ?_
      (h.put val rfl (fun _ bad => nomatch bad))
    simp only [execute,act,read]; rfl
  · next d width rs act =>
    obtain ⟨is,get,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,fits,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨xs,read,pairs⟩ := h.readWords get
    obtain ⟨array,small⟩ := array_words pairs (passed fits)
    have val : Info.Holds (.owned width xs.length (sliceWord xs)) (.array width is) :=
      ⟨xs,rfl,pairs,small⟩
    refine written (w := {dst := .reg d}) hit (by rw [act]; rfl) ?_
      (h.put val rfl (fun _ bad => nomatch bad))
    simp only [execute,act,arrayArgs,read,Option.bind_some,array]; rfl
  · next d x take act =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨v,read,val⟩ := h.values _ _ get
    refine written (w := ⟨d,if take then some x else none,none⟩) hit (by rw [act]; rfl) ?_
      (h.put val rfl ?_)
    · simp only [execute,act,read]; rfl
    · intro k test
      unfold mirror at test
      split at test
      · cases test
        simp [Witness.Valid,Write.set,Stack.write,Frame.write,read]
      · contradiction
  · next _ _ _ _ act =>
    exact readField_sound h hit (by rw [act]; rfl) (fun _ read => by simp only [execute,act,read,write]) ok
  · next _ _ _ _ _ _ act =>
    exact readField_sound h hit (by rw [act]; rfl) (fun _ read => by simp only [execute,act,read,write]) ok
  · next _ _ _ _ _ act => exact replaceField_sound h hit act ok
  · next _ _ _ _ act => exact tagStep_sound h hit act ok
  · contradiction

end Oath.BIR.Generic.Safety
