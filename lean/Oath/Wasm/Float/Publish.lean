import Oath.Wasm.Float.Stack

/- A single Wasm arithmetic instruction may have fewer replies than BIR.
   To realize the full BIR set, save its actual bits. Only for a positive
   canonical NaN, select a fresh arithmetic reply on a noncanonical NaN.
   Either sign of a canonical result is legal at the first instruction,
   so every BIR payload has a witness. All other words pass unchanged.
   A transport has no such suffix, even when its bits denote a NaN. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Produced)
open Linear (Seq raw_bits)
set_option backward.match.sparseCases false

abbrev Yields (c : Site) (ls : Locals) (s : Seq) (p : Nat → Prop) :=
  Runs c ls [] s p (fun _ => ls) (fun a => [raw a])

def publish : Option FP → Nat → Nat → Prop
  | none => Eq
  | some f => Produced f

def Outputs (c : Site) (ls : Locals) (s : Seq) (fmt : Option FP) (p : Nat → Prop) :=
  ∃ q, Yields c ls s q ∧ (∀ f, fmt = some f → ∀ a, q a → a < 2^f.width) ∧
    ∀ z, p z ↔ ∃ a, q a ∧ publish fmt a z

def freshNaN (f : FP) : Seq :=
  read f (.lit (f.nan+1)) ++ [(.numeric (if f = .f32 then 0x91 else 0x9f),[floatType f])] ++ pack f

def pick (f : FP) (n : Nat) : Seq :=
  [(.localGet n,[.i64]),(.localGet n,[.i64,.i64]),(i64 f.nan,[.i64,.i64,.i64]),
   (.numeric 0x51,[.i64,.i64,.i64,.i64]),(.select none,[.i32,.i64,.i64])]

def commit (s : Seq) (n : Nat) : Option FP → Seq
  | none => s ++ save n
  | some f => (s ++ save n) ++ (freshNaN f ++ pick f n ++ save n)

variable {c : Site} {ls : Locals} {a b n : Nat} {f : FP} {s : Seq}
  {p q : Nat → Prop} {fmt : Option FP}

theorem Outputs.exact (h : Yields c ls s p) : Outputs c ls s none p :=
  ⟨p,h,(fun _ e => nomatch e),fun z => ⟨fun h => ⟨z,h,rfl⟩,fun ⟨_,h,eq⟩ => (show _ = z from eq) ▸ h⟩⟩

theorem Outputs.arithmetic (h : Yields c ls s q) (small : a < 2^f.width) (canonical : q a)
    (sound : ∀ b, q b → Produced f a b) : Outputs c ls s (some f) (Produced f a) := by
  refine ⟨q,h,?_,fun z => ⟨fun hz => ⟨a,canonical,hz⟩,?_⟩⟩
  · intro _ eq b hb; cases eq; exact chosen small (sound b hb)
  rintro ⟨b,hb,out⟩
  change Produced f b z at out
  rcases sound b hb with rfl|⟨eq,_⟩
  · exact out
  · rcases out with rfl|⟨_,quiet⟩
    · exact sound _ hb
    · exact .inr ⟨eq,quiet⟩

theorem freshNaN_exact (f : FP) : Yields c ls (freshNaN f) (Produced f f.nan) := by
  let op := if f = .f32 then 0x91 else 0x9f
  have lt : f.nan+1 < 2^f.width := by cases f <;> decide
  have first : Exact c ls [] (read f (.lit (f.nan+1))) ls [bits f (f.nan+1)] :=
    read_float (n := 0) ⟨room lt,rfl⟩ lt
  have eff : Numeric.effect op = some (Numeric.unary (floatType f) (floatType f)) := by
    cases f <;> rfl
  have eq : Numeric.one op (bits f (f.nan+1)).bits = .arithmetic f f.nan := by
    rw [bit_value lt]
    have nan : f.math 0 (f.nan+1) = f.nan := by
      have high : f.infinity < f.mag (f.nan+1) := by cases f <;> decide
      simp only [FP.math,high,↓reduceIte,Nat.zero_ne_one]
    have law (x : Nat) : Numeric.one op x = .arithmetic f (f.math 0 x) := by unfold op; cases f <;> rfl
    rw [law,nan]
  have run := first.pre (arithmetic1 eff eq f.nan_lt)
  have free : scalarInput (floatType f) (word (floatType f) (f.nan+1)).bits = false := by
    cases f <;> decide
  rw [free] at run
  exact (run.post (dst' := fun _ => ls) (out' := fun x => [raw x])
    (fun _ h => Exact.pack h.produced.bounds.2)).map
    (fun x h => ⟨x,h.produced,rfl,rfl⟩) (fun x h => ⟨x,ResultLane.free.mpr h,rfl,rfl⟩)

theorem pick_exact (ty : c.ty n = some .i64) (lt : a < 2^64) :
    Exact c (put ls n (raw a)) [raw b] (pick f n) (put ls n (raw a))
      [raw (if a = f.nan then b else a)] := by
  have get := read_after (ls := ls) (a := a) ty
  have small := room f.nan_lt
  have eq : Numeric.two 0x51 (raw a).bits (raw f.nan).bits = .exact (a == f.nan).toNat := by
    rw [raw_bits lt,raw_bits small]; rfl
  refine Exact.seq (Exact.pure (fun _ => get_word ty get)) (Exact.seq
    (Exact.pure (fun _ => get_word ty get)) (Exact.seq (Exact.pure (fun _ => literal_word small))
      (Exact.seq (Exact.pure (fun _ => two_words (t := .i32) rfl eq)) (Exact.pure ?_))))
  intro rest
  by_cases same : a = f.nan
  · rw [ite_eq_left same,beq_iff_eq.mpr same]; rfl
  · rw [ite_eq_right same,beq_eq_false_iff_ne.mpr same]; rfl

theorem publish_exact (ty : c.ty n = some .i64) (lt : a < 2^64) :
    Runs c (put ls n (raw a)) [] (freshNaN f ++ pick f n ++ save n) (Produced f a)
      (fun z => put ls n (raw z)) (fun _ => []) := by
  have again (z : Nat) : put (put ls n (raw a)) n (raw z) = put ls n (raw z) := by
    simp [put,List.filter_filter]
  have go : Runs c (put ls n (raw a)) [] (freshNaN f ++ pick f n) (Produced f f.nan)
      (fun _ => put ls n (raw a)) (fun _b => [raw (if a = f.nan then _b else a)]) :=
    (freshNaN_exact f).post (fun _ _ => pick_exact ty lt)
  apply Runs.post (dst := fun _ => put ls n (raw a)) (out := fun b => [raw b])
  · apply go.map
    · intro b h
      by_cases eq : a = f.nan
      · exact ⟨b,eq.symm ▸ h,rfl,by rw [ite_eq_left eq]⟩
      · exact ⟨a,.inl rfl,rfl,by rw [ite_eq_right eq]⟩
    · intro b h
      by_cases eq : a = f.nan
      · exact ⟨b,eq ▸ h,rfl,by rw [ite_eq_left eq]⟩
      · exact ⟨_,.inl rfl,rfl,by rw [ite_eq_right eq,h.exact eq]⟩
  · intro b _
    rw [← again b]
    exact write ty

theorem Outputs.store (h : Outputs c ls s fmt p) (ty : c.ty n = some .i64) :
    Runs c ls [] (commit s n fmt) p (fun z => put ls n (raw z)) (fun _ => []) := by
  obtain ⟨q,run,small,eq⟩ := h
  have saved : Runs c ls [] (s ++ save n) q (fun z => put ls n (raw z)) (fun _ => []) :=
    run.post (fun _ _ => write ty)
  cases fmt with
  | none =>
    exact saved.map (fun x hx => ⟨x,(eq x).mpr ⟨x,hx,rfl⟩,rfl,rfl⟩)
      (fun y hy => by obtain ⟨x,hx,e⟩ := (eq y).mp hy; cases e; exact ⟨_,hx,rfl,rfl⟩)
  | some f =>
    exact saved.bind (r := Produced f) (fun a ha => publish_exact ty (room (small f rfl a ha))) eq

end Oath.Wasm.Structural.Float
