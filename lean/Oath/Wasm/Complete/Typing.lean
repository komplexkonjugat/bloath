import Oath.Wasm.Complete.Binary

/- The layout pass works on signature/body pairs. It resolves operands
   and infers the stack at each boundary in a single forward pass. The
   independent checker instead walks the decoded function/type indices
   and checks scope separately from the operand stack. -/
namespace Oath.Wasm.Structural.Complete
open Wrappers (Sibling)
set_option backward.match.sparseCases false

def infer (m : Module) (s : Signature) (b : Body) (c : Validation.Context) :
    List Instr → Bool
  | [] => false
  | op::xs =>
    m.opOK s b op &&
      if xs.isEmpty then op == .finish && c.outer.isEmpty && c.stack.ends c.goal
      else (c.advance m s b op).any fun d => infer m s b d xs

def typeBody (m : Module) (s : Signature) (b : Body) :=
  b.locals.foldl (fun n g => n + g.1) s.params.length < 2^32 &&
    infer m s b ⟨Validation.live [],s.effect.push,[s.effect.push],[]⟩ b.ops

def File.typed (f : File) :=
  Module.unique f.names && f.names.all f.module.exportOK &&
    (f.signatures.zip f.code).all (fun (s,b) => typeBody f.module s b)

variable {f : File} {m : Module} {sig : Signature} {b : Body} {c : Validation.Context}
  {xs : List Instr} {t : Nat}

theorem inferred (ok : infer m sig b c xs) :
    xs.all (m.opOK sig b) ∧ Validation.check m sig b c xs := by
  induction xs generalizing c with
  | nil => contradiction
  | cons op xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.all_cons,Bool.and_eq_true_iff]
    cases xs with
    | nil =>
      have h : (op == .finish && c.outer.isEmpty && c.stack.ends c.goal) = true := rest
      have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      subst op
      exact ⟨⟨one,rfl⟩,h⟩
    | cons x xs =>
      obtain ⟨d,get,h⟩ := any_some (show (c.advance m sig b op).any
        (fun d => infer m sig b d (x::xs)) from rest)
      refine ⟨⟨one,(ih h).1⟩,?_⟩
      change (c.advance m sig b op).any (fun d => Validation.check m sig b d (x::xs)) = true
      rw [get]; exact (ih h).2

theorem number_at {ss : List Signature} {k : Nat} (lt : k < ss.length) :
    ∃ s, lookup ss k = some s := by
  induction ss generalizing k with
  | nil => contradiction
  | cons s ss ih =>
    cases k with
    | zero => exact ⟨s,rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem paired_at {ss : List Signature} {bs : List Body} {k : Nat}
    (row : (k,b) ∈ (List.range ss.length).zip bs) :
    ∃ s, lookup ss k = some s ∧ (s,b) ∈ ss.zip bs := by
  induction ss generalizing k bs with
  | nil => contradiction
  | cons s ss ih =>
    cases bs with
    | nil => simp at row
    | cons a bs =>
      rw [List.length_cons,List.range_succ_eq_map,List.zip_cons_cons] at row
      rcases List.mem_cons.mp row with eq|tail
      · cases eq; exact ⟨_,rfl,.head _⟩
      rw [List.zip_map_left] at tail
      obtain ⟨⟨j,v⟩,mem,eq⟩ := List.mem_map.mp tail
      cases eq
      obtain ⟨_,hit,h⟩ := ih mem
      exact ⟨_,hit,.tail _ h⟩

theorem row_at (row : (t,b) ∈ f.module.rows) :
    ∃ s, lookup f.module.types t = some s ∧ (s,b) ∈ f.signatures.zip f.code := by
  change (t,b) ∈ ((List.range f.signatures.length).map Nat.succ).zip f.code at row
  rw [List.zip_map_left] at row
  obtain ⟨⟨k,v⟩,mem,eq⟩ := List.mem_map.mp row
  cases eq
  obtain ⟨_,hit,h⟩ := paired_at mem
  exact ⟨_,hit,h⟩

theorem File.layout (read : f.others.mapM Sibling.read = some f.original) (ok : f.typed) :
    f.module.layout ∧ f.module.declarations := by
  have unique := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have len : f.numbers.length = f.code.length := by
    simp only [numbers,code,signatures,List.length_map,List.length_range,List.length_append,
      Wrappers.sibling_count read]
  have mem : f.module.allMemories = [⟨f.pages,some f.pages⟩] := by
    unfold module imports; cases f.service <;> rfl
  have decl : f.module.allFunctions.all (fun i => (lookup f.types i).isSome) := by
    rw [Module.allFunctions,List.all_append,Bool.and_eq_true_iff]
    constructor
    · unfold module imports; cases f.service <;> rfl
    · apply List.all_eq_true.mpr
      intro i hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      obtain ⟨_,hit⟩ := number_at (List.mem_range.mp hk)
      change (lookup f.signatures k).isSome = true
      rw [hit]; rfl
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decl,rfl⟩,rfl⟩,rfl⟩⟩
  rw [Module.layout,mem]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len,rfl⟩,rfl⟩,unique⟩,rfl⟩

theorem File.validation (read : f.others.mapM Sibling.read = some f.original) (ok : f.typed) :
    f.module.validated := by
  obtain ⟨both,typed⟩ := Bool.and_eq_true_iff.mp ok
  have good (row : Nat × Body) (h : row ∈ f.module.rows) :
      f.module.bodyOK row ∧ (lookup f.module.types row.1).any
        (fun s => Validation.body f.module s row.2) := by
    obtain ⟨k,b⟩ := row
    obtain ⟨s,hit,mem⟩ := row_at h
    obtain ⟨len,stack⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp typed _ mem)
    obtain ⟨scope,body⟩ := inferred stack
    simp only [Module.bodyOK,hit]
    exact ⟨Bool.and_eq_true_iff.mpr ⟨len,scope⟩,body⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr (layout read ok),
    Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp both).2,
      List.all_eq_true.mpr (fun x hx => (good x hx).1)⟩⟩,
    List.all_eq_true.mpr (fun x hx => (good x hx).2)⟩

theorem validator_complete (read : f.others.mapM Sibling.read = some f.original) (size : f.fits)
    (typed : f.typed) :
    decode f.encode = some f.module ∧ validate f.encode = some f.module := by
  have h := File.validation read typed
  have back : decode f.encode = some f.module :=
    Option.filter_eq_some_iff.mpr ⟨serialization read size,(Bool.and_eq_true_iff.mp h).1⟩
  exact ⟨back,Option.filter_eq_some_iff.mpr ⟨back,h⟩⟩

end Oath.Wasm.Structural.Complete
