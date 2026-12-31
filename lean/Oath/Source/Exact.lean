import Oath.Source.File

/- The scanner has two independent checks: spans advance by exactly
   the gap and spelling lengths, and all bytes, including final trivia,
   reconstruct the input. Connect them to a slice of the original file. -/
namespace Oath.Source
set_option backward.match.sparseCases false

theorem lex_deterministic {b : Bytes} {s t : Stream}
    (hs : lex b = some s) (ht : lex b = some t) : s = t :=
  Option.some.inj (hs.symm.trans ht)

theorem lex_exact {b : Bytes} {s : Stream} (h : lex b = some s) :
    validInput b = true ∧ aligned 0 s.tokens = true ∧ s.source = b := by
  unfold lex at h
  split at h
  · rename_i input
    split at h
    · contradiction
    · split at h
      · rename_i checked
        cases Option.some.inj h
        exact ⟨input,checked⟩
      · contradiction
  · contradiction

private theorem splitToken {ts : List Token} {t : Token} (mem : t ∈ ts)
    {pre : Bytes} (ok : aligned pre.length ts = true) (ending : Bytes) :
    t.text ≠ [] ∧ ∃ before after : Bytes, t.start = before.length ∧
      pre ++ (ts.flatMap (fun x => x.gap ++ x.text) ++ ending) = before ++ (t.text ++ after) := by
  induction ts generalizing pre with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons x xs ih =>
    simp only [aligned, Bool.and_eq_true, Nat.beq_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at ok
    rcases ok with ⟨⟨pos,ne⟩,tail⟩
    rcases List.mem_cons.mp mem with eq | later
    · subst x
      refine ⟨ne,pre ++ t.gap,xs.flatMap (fun y => y.gap ++ y.text) ++ ending,?_,?_⟩
      · rw [List.length_append,pos]
      · simp only [List.flatMap_cons, List.append_assoc]
    · have step : aligned (pre ++ (x.gap ++ x.text)).length xs = true := by
        rw [List.length_append, List.length_append, ← Nat.add_assoc, ← pos]
        exact tail
      have result := ih later step
      simpa only [List.flatMap_cons, List.append_assoc] using result

theorem token_split {b : Bytes} {s : Stream} {t : Token}
    (h : lex b = some s) (mem : t ∈ s.tokens) :
    t.text ≠ [] ∧ ∃ before after : Bytes,
      t.start = before.length ∧ b = before ++ (t.text ++ after) := by
  obtain ⟨_,ok,src⟩ := lex_exact h
  rw [← src]
  exact splitToken (pre := []) mem ok s.trailing

theorem token_bounds {b : Bytes} {s : Stream} {t : Token}
    (h : lex b = some s) (mem : t ∈ s.tokens) : t.start < t.stop ∧ t.stop ≤ b.length := by
  obtain ⟨ne,pre,post,pos,rfl⟩ := token_split h mem
  refine ⟨Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ne),?_⟩
  rw [Token.stop, pos, List.length_append, List.length_append, ← Nat.add_assoc]
  exact Nat.le_add_right _ _

theorem token_slice {b : Bytes} {s : Stream} {t : Token}
    (h : lex b = some s) (mem : t ∈ s.tokens) :
    (b.drop t.start).take (t.stop - t.start) = t.text := by
  obtain ⟨_,pre,post,pos,rfl⟩ := token_split h mem
  rw [Token.stop, Nat.add_sub_cancel_left, pos, List.drop_left, List.take_left]

theorem complete_iff {p : Reader.P α} {s : Stream} {a : α} :
    complete p s = some a ↔ p.run s.tokens = some (a,[]) := by
  constructor
  · unfold complete
    cases p.run s.tokens with
    | none => intro h; contradiction
    | some result =>
      rcases result with ⟨x,ts⟩
      cases ts with
      | nil =>
        intro h
        cases Option.some.inj h
        rfl
      | cons => intro h; contradiction
  · intro h
    rw [complete, h]

theorem parseTokens_deterministic {s : Stream} {x y : File}
    (hx : parseTokens s = some x) (hy : parseTokens s = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem parse_deterministic {b : Bytes} {x y : File}
    (hx : parse b = some x) (hy : parse b = some y) : x = y :=
  Option.some.inj (hx.symm.trans hy)

theorem parse_exact {b : Bytes} {f : File} (h : parse b = some f) :
    ∃ s, lex b = some s ∧ s.source = b ∧ Reader.file.run s.tokens = some (f,[]) := by
  obtain ⟨s,hs,hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨s,hs,(lex_exact hs).2.2,complete_iff.mp hf⟩

theorem parseExpr_exact {b : Bytes} {e : Expr} (h : parseExpr b = some e) :
    ∃ s, lex b = some s ∧ s.source = b ∧ (Reader.expr true 0).run s.tokens = some (e,[]) := by
  obtain ⟨s,hs,he⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨s,hs,(lex_exact hs).2.2,complete_iff.mp he⟩

theorem trailing_refused {b : Bytes} {s : Stream} {f : File} {t : Token} {ts : List Token}
    (hs : lex b = some s) (hf : Reader.file.run s.tokens = some (f,t::ts)) : parse b = none := by
  rw [parse, hs]
  change complete Reader.file s = none
  rw [complete, hf]

end Oath.Source
