import Oath.Wasm.Complete.Instructions

namespace Oath.Wasm.Structural.Complete
open Wrappers (Sibling)
set_option backward.match.sparseCases false

def localBytes (g : Nat × Val) := uleb 5 g.1 ++ [valByte g.2]

def payload (b : Body) := vecBytes localBytes b.locals ++ b.ops.flatMap wordBytes
def framed (b : Body) := lengthen (payload b)

def representable (b : Body) :=
  b.locals.length < 2^32 && b.locals.all (·.1 < 2^32) &&
    balanced [] b.ops && (payload b).length < 2^32

variable {b : Body} {xs ys : Bytes} {n i : Nat} {ss : List Sibling} {bs : List Body}

theorem local_field {g : Nat × Val} (h : g.1 < 2^32) :
    Writes (do return (← u32,← valueType)) (localBytes g) g := by
  have x := write32 h
  have y := val_field g.2
  refine ⟨x.bytes.append y.bytes,fun t => ?_⟩
  rw [localBytes,List.append_assoc,consume (x.get _),consume (y.get _)]; rfl

theorem body_field (h : representable b) : Writes functionBody (framed b) b := by
  simp only [representable,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨count,all⟩,ops⟩,size⟩ := h
  have groups := vector_fields (write := localBytes) count
    (fun g hg => local_field (of_decide_eq_true (List.all_eq_true.mp all g hg)))
  obtain ⟨bytes,read⟩ := expression_field ops
  have e : body (payload b) = some (b,[]) := by
    rw [body,payload,consume (groups.get _),consume read]; rfl
  have len := write32 size
  have f := Writes.frame (groups.bytes.append bytes) e
  refine ⟨len.bytes.append f.bytes,fun tail => ?_⟩
  rw [framed,lengthen,List.append_assoc,functionBody,len.get,Option.bind_eq_bind,Option.bind_some]
  exact f.get _

-- A sibling may have a padded size prefix. Preserve the bytes of this
-- prefix as well as the (possibly non-structural) body that follows.
theorem unsigned_suffix (h : unsigned i xs = some (n,ys)) (tail : Bytes) :
    unsigned i (xs ++ tail) = some (n,ys ++ tail) := by
  induction i generalizing xs n with
  | zero => contradiction
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      have lt : a < 256 := by
        by_cases small : a < 256
        · exact small
        · rw [unsigned] at h
          simp only [bind,StateT.bind,byte,ite_eq_right small,Option.bind] at h
          contradiction
      have got (l : Bytes) : byte (a::l) = some (a,l) := (Writes.byte lt).get l
      rw [unsigned,consume (got _)] at h
      rw [unsigned,List.cons_append,consume (got _)]
      split at h
      · next ok => rw [ite_eq_left ok]; cases h; rfl
      · next no =>
        rw [ite_eq_right no]
        dsimp only [bind,StateT.bind] at h
        obtain ⟨⟨k,rest⟩,sub,eq⟩ := Option.bind_eq_some_iff.mp h
        cases eq
        rw [consume (ih sub)]; rfl

theorem sibling_field {s : Sibling} (oct : Octets s.bytes) (h : s.read = some b) :
    Writes functionBody s.bytes b := by
  obtain ⟨⟨f,tail⟩,hit,done⟩ := Option.bind_eq_some_iff.mp h
  cases tail <;> try contradiction
  obtain ⟨_,eq⟩ := guarded done
  cases eq
  obtain ⟨data,len,read⟩ := body_exact hit
  rw [List.append_nil] at len
  obtain ⟨⟨_,_⟩,size,rest⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj (size.symm.trans len)
  obtain ⟨⟨payload',tail'⟩,fixed',_⟩ := Option.bind_eq_some_iff.mp rest
  have eq' : data = payload' := by
    unfold fixed at fixed'
    rw [List.take_length] at fixed'
    dsimp only at fixed'
    split at fixed' <;> cases fixed'; rfl
  have all := (fixed_exact fixed').2.2
  subst payload'
  have f := Writes.frame (List.all_eq_true.mpr (fun x hx => decide_eq_true (all x hx)) :
    Octets data) read
  obtain ⟨u,ok⟩ := Option.filter_eq_some_iff.mp len
  refine ⟨oct,fun t => ?_⟩
  have length : u32 (s.bytes ++ t) = some (data.length,data ++ t) :=
    Option.filter_eq_some_iff.mpr ⟨unsigned_suffix u t,ok⟩
  rw [functionBody,length,Option.bind_eq_bind,Option.bind_some]
  exact f.get _

theorem siblings_field (oct : ∀ s ∈ ss, Octets s.bytes) (read : ss.mapM Sibling.read = some bs)
    {more : List Body} (enc : ∀ b ∈ more, representable b) (acc : List Body) :
    Writes (many functionBody (bs ++ more).length acc)
      (ss.flatMap Sibling.bytes ++ more.flatMap framed) (acc.reverse ++ (bs ++ more)) := by
  induction ss generalizing bs acc with
  | nil =>
    cases read
    exact many_fields (write := framed) (fun b hb => body_field (enc b hb)) acc
  | cons s ss ih =>
    rw [List.mapM_cons] at read
    obtain ⟨b,one,h⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    have next := ih (fun x hx => oct x (.tail _ hx)) tail (b::acc)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at next
    rw [List.cons_append,List.length_cons,many,List.flatMap_cons,List.append_assoc]
    exact Writes.bind (k := fun x => many functionBody _ (x::acc))
      (sibling_field (oct _ (.head _)) one) next

end Oath.Wasm.Structural.Complete
