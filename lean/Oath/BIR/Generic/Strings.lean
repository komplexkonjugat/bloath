import Oath.BIR.Generic.Arrays

/- String positions and lengths count bytes. The u64 bound is checked
   before indexing, and equality compares the complete byte sequences. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem text_iff {s : State} :
    text s r = some xs ↔ s.frame.get (.reg r) = some (.text xs) ∧ validText xs := by
  cases h : s.frame.get (.reg r) with
  | none => simp [text,h]
  | some v =>
    cases v <;> simp [text,h,guard]
    next ys =>
      by_cases good : validText ys
      · simp [good]; rintro rfl; assumption
      · simp only [good]
        exact ⟨by nofun,fun ⟨eq,h⟩ => False.elim (good (eq ▸ h))⟩

theorem text_byte (live : text s r = some xs) (bound : i < xs.length) :
    xs.length < 2^64 ∧ Wire.itemAt xs i = some (sliceWord xs i) ∧ sliceWord xs i < 256 := by
  obtain ⟨len,bytes⟩ := Bool.and_eq_true_iff.mp (text_iff.mp live).2
  refine ⟨of_decide_eq_true len,by rw [slice_lookup,ite_eq_left bound],?_⟩
  clear len live
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ bound)
  | cons x xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_cons ▸ bytes)
    cases i with
    | zero => exact of_decide_eq_true a
    | succ i => exact ih (Nat.lt_of_succ_lt_succ bound) b

theorem strConst_frame (valid : validText xs) (s : State) (d : Nat)
    (p : Code) (mode : Mode) (m : Memory) :
    let t := s.write (.reg d) (.text xs)
    execute p mode s m {action := .strConst d xs} = .tick (.run t) m ∧
      text t d = some xs ∧ t.saved = s.saved ∧
      ∀ loc, loc ≠ .reg d → t.frame.get loc = s.frame.get loc := by
  exact ⟨rfl,text_iff.mpr ⟨by simp [Stack.write,Frame.write],valid⟩,rfl,
    fun loc ne => (assign_frame s _ loc _ ne).1⟩

theorem strEq_frame (left : text s x = some xs) (right : text s y = some ys)
    (d : Nat) (p : Code) (mode : Mode) (m : Memory) :
    let t := write s d (if xs = ys then 1 else 0)
    execute p mode s m {action := .strEq d x y} = .tick (.run t) m ∧
      (word t d = some 1 ↔ xs = ys) ∧ (word t d = some 0 ↔ xs ≠ ys) ∧
      t.saved = s.saved ∧ ∀ loc, loc ≠ .reg d → t.frame.get loc = s.frame.get loc := by
  intro t
  obtain ⟨get,_,_,_,_,frame⟩ := write_frame s d (if xs = ys then 1 else 0)
  refine ⟨?_,?_,?_,rfl,frame⟩
  · by_cases eq : xs = ys <;> simp only [execute,sameText,left,right,t,eq] <;> simp [eq]
  · rw [get]; by_cases eq : xs = ys <;> simp [eq]
  · rw [get]; by_cases eq : xs = ys <;> simp [eq]

theorem strByte_step (live : text s r = some xs) (ix : operand s 64 j = some i)
    (bound : i < xs.length) (m : Memory) (d : Nat) (o : Origin) :
    let t := write s d (sliceWord xs i)
    let c := Check.strByte d r j
    checked s m o c .checked = .tick (.run t) m ∧
      checked s m o c .proved = .tick (.run t) m ∧
      word t d = Wire.itemAt xs i ∧ sliceWord xs i < 2^8 ∧
      t.saved = s.saved ∧ ∀ loc, loc ≠ .reg d → t.frame.get loc = s.frame.get loc := by
  obtain ⟨_,atIndex,small⟩ := text_byte live bound
  obtain ⟨get,_,_,_,_,frame⟩ := write_frame s d (sliceWord xs i)
  refine ⟨?_,?_,get.trans atIndex.symm,small,rfl,frame⟩ <;>
    simp [checked,checked.resolve,Check.eval,live,ix,bound]

theorem strByte_bounds (live : text s r = some xs) (ix : operand s 64 j = some i)
    (outside : xs.length ≤ i) (m : Memory) (d : Nat) (o : Origin) :
    let c := Check.strByte d r j
    checked s m o c .checked = finish s m (.trap 3 o) ∧
      checked s m o c .proved = finish s m (.proofGap o) := by
  simp [checked,checked.resolve,Check.eval,live,ix,Nat.not_lt.mpr outside]

theorem strByte_invalid (bad : text s r = none ∨ operand s 64 j = none)
    (m : Memory) (d : Nat) (o : Origin) (b : Bounds) :
    ¬ Precondition (.strByte d r j) s m ∧
      checked s m o (.strByte d r j) b = finish s m .unsupported := by
  have absent : (Check.strByte d r j).eval s m = none := by
    rcases bad with bad | bad
    · simp [Check.eval,bad]
    · cases h : text s r <;> simp [Check.eval,h,bad]
  cases b <;> simp [Precondition,absent,checked,checked.resolve,Check.rejectsMax]

theorem strByte_wide (index : word s j = some i) (wide : 2^64 ≤ i)
    (m : Memory) (d r : Nat) (o : Origin) (b : Bounds) :
    ¬ Precondition (.strByte d r j) s m ∧
      checked s m o (.strByte d r j) b = finish s m .unsupported := by
  apply strByte_invalid
  right
  simp [operand,index,guard,Nat.not_lt.mpr wide]

theorem strByte_max (s : State) (m : Memory) (o : Origin) (d r j n : Nat) :
    checked s m o (.strByte d r j) (.indexMax n) = finish s m .unsupported := rfl

namespace V31

theorem strByte_decode (l : Layout) (own : Option Ownership) (d r j : Nat) (b : Bounds) (span : Wire.Span) :
    project l own (.StrByte d r j (b,span)) =
      if l.reg d = some (.number ⟨8,false⟩) ∧ l.stringReg r ∧
          l.reg j = some (.number ⟨64,false⟩) ∧ (b = .checked ∨ b = .proved)
      then some (.guard (.strByte d r j) b,[span]) else none := by
  delta project
  cases b <;> simp [guard] <;> split <;> rfl

theorem strByte_max_refused (l : Layout) (own : Option Ownership) (d r j n : Nat)
    (span : Wire.Span) (bytes : List Nat) :
    rowAction l own (.StrByte d r j (.indexMax n,span)) bytes = none := rfl

theorem string_decode (l : Layout) (own : Option Ownership) (d x y : Nat) (xs : List Nat) :
    project l own (.StrConst d xs) =
      (if l.reg d = some .text ∧ validText xs then plainOp (.strConst d xs) else none) ∧
    project l own (.StrLen d x) =
      (if l.reg d = some (.number ⟨64,false⟩) ∧ l.stringReg x then plainOp (.strLen d x) else none) ∧
    project l own (.StrEq d x y) =
      (if l.reg d = some .boolean ∧ l.stringReg x ∧ l.stringReg y then plainOp (.strEq d x y) else none) := by
  refine ⟨?_,?_,?_⟩ <;> delta project <;> simp only [guard] <;> split <;> rfl

end V31
end Oath.BIR.Generic
