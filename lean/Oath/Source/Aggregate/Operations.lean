import Oath.Source.Aggregate.Access

namespace Oath.Source.Aggregate
open BIR.Generic
set_option backward.match.sparseCases false

theorem Reads.cons (h : Reads s (a::as) vs) :
    ∃ v rest, vs = v::rest ∧ s.frame.get a = some v ∧ Reads s as rest := by
  cases vs <;> simp [Reads] at h
  exact ⟨_,_,rfl,h⟩

theorem Reads.nil (h : Reads s [] vs) : vs = [] := by cases vs <;> first | rfl | contradiction

theorem Reads.regs (h : Reads s (rs.map BIR.Loc.reg) vs) : gather s rs = some vs := by
  induction rs generalizing vs with
  | nil => cases h.nil; rfl
  | cons a rs ih =>
    obtain ⟨_,_,rfl,get,rest⟩ := Reads.cons h
    have tail := ih rest
    unfold gather at tail ⊢
    rw [List.mapM_cons,get,tail]; rfl

theorem scalar_step {op : Scalar.Op} {r : Wiring} {s : BIR.Generic.State}
    (reads : Reads s (r.inputs (.calc op)) vs)
    (run : Op.run (.calc op) vs = some out)
    (safe : r.inferred = true → ∀ k, out ≠ .error k)
    (row : i.action = r.action (.calc op)) (p mode m) :
    execute p mode s m i = answer s m i.origin (.reg r.d) out := by
  obtain ⟨a,_,rfl,ha,rest⟩ := Reads.cons reads
  obtain ⟨b,_,rfl,hb,rest⟩ := rest.cons
  cases rest.nil
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨y,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  obtain ⟨rfl,sx⟩ := bits_word hx
  obtain ⟨rfl,sy⟩ := bits_word hy
  have wa : word s r.a = some x := by rw [word,ha]; rfl
  have wb : word s r.b = some y := by rw [word,hb]; rfl
  cases op with
  | checked t op =>
    rw [execute,row,Wiring.action,Scalar.Op.action]
    apply checked_step _ safe
    change x < t.modulus at sx
    change y < t.modulus at sy
    simp only [BIR.Generic.Check.eval,wa,wb,Scalar.Op.run,Scalar.arithmetic_agrees]
    cases h : calculate t op x y <;> simp [guard,sx,sy,h] <;> rfl
  | binary t k =>
    simp only [execute,row,Wiring.action,Scalar.Op.action,wa,wb,bind,Option.bind_some,k.agrees sx sy]
    rfl
  | cast t u =>
    change x < 2^t.bits at sx
    simp only [execute,row,Wiring.action,Scalar.Op.action,operand_iff.mpr ⟨wa,sx⟩]
    rfl
  | complement t =>
    change x < 2^t.width at sx
    simp only [execute,row,Wiring.action,Scalar.Op.action,operand_iff.mpr ⟨wa,sx⟩]
    rfl

theorem length_step {r : Wiring} {s : BIR.Generic.State}
    (reads : Reads s (r.inputs (.length q)) vs) (run : Op.run (.length q) vs = some out)
    (row : i.action = r.action (.length q)) (p mode m) :
    execute p mode s m i = answer s m i.origin (.reg r.d) out := by
  cases q <;> obtain ⟨a,_,rfl,h,rest⟩ := Reads.cons reads <;> cases rest.nil <;>
    obtain ⟨n,len,done⟩ := Option.bind_eq_some_iff.mp run <;> cases done
  · obtain ⟨v,e,rfl⟩ := array_length h len m
    simp only [execute,row,Wiring.action,e]; rfl
  · obtain ⟨xs,rfl,lt⟩ := size_vec len
    simp [execute,row,Wiring.action,bufferView,h,guard,lt]; rfl
  · obtain ⟨xs,val,rfl⟩ := Option.map_eq_some_iff.mp (show (string a).map List.length = some n from len)
    simp only [execute,row,Wiring.action,text_read h,val]; rfl

theorem access_step {r : Wiring} {s : BIR.Generic.State}
    (reads : Reads s (r.inputs (.read q)) vs) (run : Op.run (.read q) vs = some out)
    (safe : r.inferred = true → ∀ k, out ≠ .error k)
    (row : i.action = r.action (.read q)) (p mode m) :
    execute p mode s m i = answer s m i.origin (.reg r.d) out := by
  cases q <;> obtain ⟨_,_,rfl,h,rest⟩ := Reads.cons reads <;>
    obtain ⟨_,_,rfl,ix,rest⟩ := rest.cons <;> cases rest.nil <;>
    simp only [execute,row,Wiring.action]
  · exact checked_step (array_read h ix run m r.d) safe _
  · exact checked_step (vec_read h ix run m r.d) safe _
  · exact checked_step (byte_read h ix run m r.d) safe _

theorem update_step {r : Wiring} {s : BIR.Generic.State}
    (reads : Reads s (r.inputs (.write q)) vs) (run : Op.run (.write q) vs = some out)
    (safe : r.inferred = true → ∀ k, out ≠ .error k)
    (row : i.action = r.action (.write q)) (p mode m) :
    execute p mode s m i = answer s m i.origin (.slot r.slot) out := by
  obtain ⟨a,_,rfl,h,rest⟩ := Reads.cons reads
  obtain ⟨_,_,rfl,ix,rest⟩ := rest.cons
  obtain ⟨_,_,rfl,src,rest⟩ := rest.cons
  cases rest.nil
  cases q <;> simp only [execute,row,Wiring.action]
  · exact checked_step (array_write h ix src run m) safe _
  · exact checked_step (vec_write h ix src run m) safe _
  · obtain ⟨_,len,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
    cases a <;> contradiction

theorem operation {op : Op} {r : Wiring} {s : BIR.Generic.State}
    (reads : Reads s (r.inputs op) vs) (run : op.run vs = some out)
    (safe : r.inferred = true → ∀ k, out ≠ .error k)
    (row : i.action = r.action op) (p mode m) :
    execute p mode s m i = answer s m i.origin (r.output op) out := by
  cases op with
  | «calc» => exact scalar_step reads run safe row p mode m
  | length => exact length_step reads run row p mode m
  | read => exact access_step reads run safe row p mode m
  | write => exact update_step reads run safe row p mode m
  | pack =>
    cases run
    simp only [execute,row,Wiring.action,Reads.regs reads]; rfl
  | array w =>
    obtain ⟨_,val,rfl⟩ := Option.map_eq_some_iff.mp run
    simp only [execute,row,Wiring.action,arrayArgs,Reads.regs reads,Option.bind_some,val]; rfl
  | literal | empty =>
    cases (Reads.nil reads); cases run
    simp only [execute,row,Wiring.action]; rfl
  | project path =>
    obtain ⟨_,_,rfl,h,rest⟩ := Reads.cons reads
    cases rest.nil
    obtain ⟨_,v,rfl⟩ := Option.map_eq_some_iff.mp run
    simp only [Wiring.action] at row
    split at row <;> simp only [execute,row,projectField,h,bind,Option.bind_some,v] <;> rfl
  | tag =>
    obtain ⟨a,_,rfl,h,rest⟩ := Reads.cons reads
    cases rest.nil
    cases a <;> try contradiction
    obtain ⟨_,g,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    obtain ⟨rfl,lt⟩ := guarded g
    simp [execute,row,Wiring.action,readTag,h,guard,lt]; rfl
  | «repeat» =>
    obtain ⟨_,_,rfl,h,rest⟩ := Reads.cons reads
    cases rest.nil
    obtain ⟨_,g,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,v,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    simp [execute,row,Wiring.action,initializer,operand_read h,v,guard,guarded g]; rfl
  | update =>
    obtain ⟨_,_,rfl,h,rest⟩ := Reads.cons reads
    obtain ⟨_,_,rfl,j,rest⟩ := rest.cons
    cases rest.nil
    obtain ⟨_,v,rfl⟩ := Option.map_eq_some_iff.mp run
    simp [execute,row,Wiring.action,updateField,h,j,v]; rfl
  | same | filled =>
    obtain ⟨_,_,rfl,h,rest⟩ := Reads.cons reads
    obtain ⟨_,_,rfl,j,rest⟩ := rest.cons
    cases rest.nil
    obtain ⟨_,v,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,u,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    first
    | simp only [execute,row,Wiring.action,sameText,text_read h,text_read j,v,u,bind,Option.bind_some]; rfl
    | simp only [execute,row,Wiring.action,Resize.eval,operand_read h,operand_read j,v,u,bind,Option.bind_some]; rfl
  | push | truncate =>
    obtain ⟨a,_,rfl,h,rest⟩ := Reads.cons reads
    obtain ⟨_,_,rfl,j,rest⟩ := rest.cons
    cases rest.nil
    cases a <;> try contradiction
    rename_i ty n xs
    cases ty <;> try contradiction
    obtain ⟨_,g,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,u,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨rfl,lt⟩ := guarded g
    have small : n < 2^64 := by first | exact lt | exact Nat.lt_trans (Nat.lt_succ_self n) lt
    simp [execute,row,Wiring.action,Resize.eval,owner,h,operand_read j,u,guard,small,lt]
    rfl

end Oath.Source.Aggregate
