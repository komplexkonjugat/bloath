import Oath.Source.Numeric.Validate
import Oath.BIR.Generic.SafetySimd

namespace Oath.Source.Numeric
open BIR.Generic
set_option backward.match.sparseCases false

def cells (width count : Nat) (v : Datum) :=
  ∃ a, v = .owned width count a ∧ Simd.Words width count ((List.range count).map a)

def Ty.Fits (v : Datum) : Ty → Prop
  | .word t => ∃ a, v = .word a ∧ a < 2^t.width
  | .float f => ∃ a, v = .word a ∧ a < 2^f.width
  | .vector t => t.VectorOf v
  | .array t => cells t.format.width t.count v
  | .mask n => cells 1 n v

def Fits (x : Env) (s : Store) (vs : Values) : Prop :=
  ∀ ⦃j v⦄, s.get j = some v → vs j = some (v.read x) ∧ v.ty.Fits (v.read x)

def machine (l : Layout) (s : Store) (vs : Values) : State :=
  ⟨l.entry,⟨s.block,s.pc,vs⟩,[]⟩

theorem Ty.bounded (t : Ty) (x) : t.Fits (t.input x) := by
  have words (w n) : Simd.Words w n ((List.range n).map fun i => x i % 2^w) := by
    refine ⟨by rw [List.length_map,List.length_range],?_⟩
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  cases t with
  | word | float => exact ⟨_,rfl,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  | vector | array | mask => exact ⟨_,rfl,words ..⟩

theorem Ty.scalar_iff {t : Ty} (h : t.scalar = true) :
    t.Fits v ↔ v = .word (number v) ∧ number v < 2^t.width := by
  cases t <;> try contradiction
  all_goals
    constructor
    · rintro ⟨a,rfl,small⟩; exact ⟨rfl,small⟩
    · rintro ⟨eq,small⟩; exact ⟨_,eq,small⟩

def arguments (f : Function) (x : Inputs) : Values
  | .slot i => (byIndex f.params i).map fun p => p.ty.input (x i)
  | .reg _ => none

theorem start (f : Function) (x) : Fits {inputs := x} (initial f) (arguments f x) := by
  intro j v read
  cases j with
  | reg => contradiction
  | slot i =>
    obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp read
    simp only [arguments,h,Option.map_some]
    exact ⟨rfl,p.ty.bounded _⟩

variable {s : Store} {vs : Values} {x : Env}

theorem Fits.write (h : Fits x s vs) (d k) (good : v.ty.Fits (v.read x)) :
    Fits x (s.write d v k) (BIR.Frame.write ⟨s.block,s.pc,vs⟩ d (v.read x) k).get := by
  intro j u read
  simp only [BIR.Frame.write] at read ⊢
  split at read
  · next eq => cases read; exact ⟨ite_eq_left eq,good⟩
  · next ne =>
    split at read <;> try contradiction
    next keep => rw [ite_eq_right ne,ite_eq_right keep]; exact h read

theorem Fits.resume (h : Fits x s vs) (d o) (good : t.Fits v) :
    Fits (x.put o v) (Numeric.resume s d t o)
      (BIR.Frame.write ⟨s.block,s.pc,vs⟩ (.reg d) v).get := by
  intro j u read
  simp only [Numeric.resume,BIR.Frame.write] at read ⊢
  split at read
  · next eq =>
    cases read
    rw [ite_eq_left eq]
    have same : Value.read (x.put o v) (.result t o) = v := ite_eq_left rfl
    rw [same]
    exact ⟨rfl,good⟩
  · next ne =>
    have keep : some j ≠ none := fun h => nomatch h
    rw [ite_eq_right keep] at read
    obtain ⟨was,ok⟩ := Option.filter_eq_some_iff.mp read
    have same : u.read (x.put o v) = u.read x := by
      cases u with
      | result _ i =>
        have diff : i ≠ o := of_decide_eq_true ok
        exact ite_eq_right diff
      | _ => rfl
    rw [same,ite_eq_right ne,ite_eq_right keep]
    exact h was

theorem Fits.atReg (h : Fits x s vs) (get : s.get (.reg r) = some v) (ty : v.ty = t)
    (l : Layout) : (machine l s vs).frame.get (.reg r) = some (v.read x) ∧ t.Fits (v.read x) :=
  ty ▸ h get

theorem Fits.operand (h : Fits x s vs) (get : s.get (.reg r) = some v) (ty : v.ty = t)
    (small : t.scalar = true) (l : Layout) :
    BIR.Generic.operand (machine l s vs) t.width r = some (number (v.read x)) := by
  obtain ⟨read,good⟩ := h.atReg get ty l
  obtain ⟨eq,size⟩ := (Ty.scalar_iff small).mp good
  refine operand_iff.mpr ⟨?_,size⟩
  rw [word,read,eq]; rfl

private theorem array_reads (h : Fits x s vs) {rs : List Nat} (l : Layout)
    (read : rs.mapM (fun r => s.get (.reg r)) = some vals)
    (types : ∀ v ∈ vals, v.ty = .float f) :
    let raw := vals.map fun v => number (v.read x)
    gather (machine l s vs) rs = some (raw.map Datum.word) ∧
      ∀ a ∈ raw, a < 2^f.width := by
  induction rs generalizing vals with
  | nil => cases read; exact ⟨rfl,fun _ e => nomatch e⟩
  | cons r rs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,ht,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨head,good⟩ := h.atReg hv (types v (.head _)) l
    obtain ⟨same,small⟩ := (Ty.scalar_iff (t := .float f) rfl).mp good
    obtain ⟨got,ok⟩ := ih ht (fun _ m => types _ (.tail _ m))
    constructor
    · unfold gather at got ⊢
      rw [List.mapM_cons,head,got,same]; rfl
    · intro a mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact small
      · exact ok a later

theorem Fits.array (h : Fits x s vs) (l : Layout) {rs : List Nat} {t : Simd}
    (len : vals.length = t.count)
    (read : rs.mapM (fun r => s.get (.reg r)) = some vals)
    (types : vals.all fun v => decide (v.ty = .float t.format)) :
    arrayArgs (machine l s vs) (some t.format.width) rs = some (arrayValue x t vals) ∧
      Ty.Fits (arrayValue x t vals) (.array t) := by
  obtain ⟨got,small⟩ := array_reads h l read (f := t.format)
    (fun v mem => of_decide_eq_true (List.all_eq_true.mp types v mem))
  let raw := vals.map fun v => number (v.read x)
  have unpack : (raw.map Datum.word).mapM Datum.asWord = some raw := by
    rw [List.mapM_map]
    exact List.mapM_pure (f := id) (l := raw) |>.trans (by rw [List.map_id]; rfl)
  have all : raw.all (· < 2^t.format.width) :=
    List.all_eq_true.mpr fun a m => decide_eq_true (small a m)
  have count : raw.length = t.count := by simp only [raw,List.length_map,len]
  constructor
  · unfold arrayArgs
    rw [got]
    change arrayData (some t.format.width) (raw.map Datum.word) = _
    refine Option.bind_eq_some_iff.mpr ⟨raw,unpack,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(),ite_eq_left all,rfl⟩
  · refine ⟨sliceWord raw,?_,?_⟩
    · rw [← count]; rfl
    · rw [← count,Safety.tabulate]
      exact ⟨rfl,small⟩

end Oath.Source.Numeric
