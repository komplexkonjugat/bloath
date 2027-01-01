import Oath.BIR.Generic.Helpers

/- Complete the scalar walk at a failing guard. The nonnegative signed
   profile ends at a negative difference or a high unsigned conversion.
   Such a prefix never counts as a concrete trap or a counterexample. -/
namespace Oath.BIR.Generic.Scalar
set_option backward.match.sparseCases false

theorem binary_observation (t : Ty) (a b : Num) (op : Bin) (x : Inputs)
    (inf : Bool) (o : Origin) (k : Nat → Move) :
    let m := arithmetic t op inf o (a.eval x) (b.eval x) k
    if passes x (binary t a b op).2 then m = k ((binary t a b op).1.eval x)
    else m = .stop (.proofGap o) ∨ (∃ kind, m = .stop (.trap kind o)) ∨
      m = .stop (.outsideProfile o) := by
  intro m
  cases op <;> simp only [m,binary,passes,Option.map_some,Option.getD_some,Option.map_none,
    Option.getD_none,Pred.eval,Num.eval,Register.eval,arithmetic,ite_true]
  case sub =>
    by_cases signed : t = .i64
    · subst t
      simp only [ite_true,Pred.eval,Num.eval,Bool.and_eq_true,decide_eq_true_eq,Ty.bits]
      split
      · rfl
      · exact .inr (.inr rfl)
    · simp only [ite_eq_right signed,Pred.eval,decide_eq_true_eq]
      split <;> cases inf <;> simp_all
  case div =>
    split
    · next pos =>
      have ne := of_decide_eq_true pos
      rw [divide_eval x t a b ne,ite_eq_right (Nat.ne_of_gt ne)]
    · next bad => rw [ite_eq_left (Nat.eq_zero_of_not_pos (mt decide_eq_true bad))]; cases inf <;> simp
  case rem =>
    split
    · next pos => simp only [ite_eq_right (Nat.ne_of_gt (of_decide_eq_true pos))]
    · next bad => rw [ite_eq_left (Nat.eq_zero_of_not_pos (mt decide_eq_true bad))]; cases inf <;> simp
  all_goals try rfl
  all_goals
    split
    · next h =>
      rw [ite_eq_left (of_decide_eq_true h)] <;>
        first | rw [Nat.shiftLeft_eq] | rw [Nat.shiftRight_eq_div_pow]
    · next h => rw [ite_eq_right (mt decide_eq_true h)]; cases inf <;> simp

inductive Outside (s : State) : Action → Prop where
  | negative (left : word s i = some a) (right : word s j = some b)
      (small : b < 2^63) (neg : a < b) :
      Outside s (Legacy.action d .i64 inf i j .sub)
  | high (read : word s i = some a) (raw : a < 2^64) (bad : 2^63 ≤ a) :
      Outside s (.cast d (Legacy.integer .u64) (Legacy.integer .i64) i)

def Failed (p : Code) (entry : Config) :=
  (∃ k o, Execution p entry (.trap k o)) ∨ (∃ o, Execution p entry (.proofGap o)) ∨
    ∃ s w i, Reachable p entry (.run s,w) ∧ fetch p (point s) = some i ∧ Outside s i.action

private theorem Failed.prepend (hit : fetch p (point s) = some i) (w : World)
    (tick : execute p w.mode s w.memory i = .tick c m)
    (bad : Failed p (c,{w with memory := m})) : Failed p (.run s,w) := by
  rcases bad with ⟨k,o,fin⟩|⟨o,fin⟩|⟨u,v,j,visit,atJ,out⟩
  · exact .inl ⟨k,o,.prepend hit w tick fin⟩
  · exact .inr (.inl ⟨o,.prepend hit w tick fin⟩)
  · have prefixPath {z} (tail : Reachable p (c,{w with memory := m}) z) :
        Reachable p (.run s,w) z := by
      induction tail with
      | start => exact .step .start ((tick_iff hit w tick).mpr rfl)
      | step _ move ih => exact .step ih move
    exact .inr (.inr ⟨u,v,j,prefixPath visit,atJ,out⟩)

private theorem binary_failure {a b : Num} {x : Inputs} {t : Ty}
    (hit : fetch p (point s) = some i) (same : Legacy.action d t inf u v op = i.action)
    (left : word s u = some (a.eval x)) (right : word s v = some (b.eval x))
    (ha : a.eval x < 2^t.bits) (hb : b.eval x < 2^t.bits)
    (bad : passes x (binary t a b op).2 = false) (w : World) : Failed p (.run s,w) := by
  by_cases shared : t = .i64 → op = .sub → b.eval x ≤ a.eval x
  · let k := fun n => Move.stop (.normal n)
    have eq := binary_observation t a b op x inf i.origin k
    rw [ite_eq_right (by rw [bad]; nofun)] at eq
    have law := Legacy.binary ha hb shared left right p w.mode w.memory d i.origin inf k
    rw [same] at law
    change Legacy.Agrees s w.memory d k _ (execute p w.mode s w.memory i) at law
    generalize arithmetic .. = old at eq law
    generalize move : execute .. = packet at law
    cases law with
    | value n => simp [k] at eq
    | trap kind o => exact .inl ⟨_,_,.prepend hit w move .done⟩
    | gap o => exact .inr (.inl ⟨_,.prepend hit w move .done⟩)
  · by_cases signed : t = .i64
    · by_cases sub : op = .sub
      · subst t op
        refine .inr (.inr ⟨s,w,i,.start,hit,?_⟩)
        rw [← same]
        exact .negative left right hb (Nat.lt_of_not_ge (fun h => shared (fun _ _ => h)))
      · exact False.elim (shared (fun _ e => False.elim (sub e)))
    · exact False.elim (shared (fun e => False.elim (signed e)))

private theorem failure {s : Store} (row : step p l s = some (.advance u g,o))
    (valid : Valid x s) (bad : passes x g = false) (w : World) :
    Failed p (.run (state l x s),w) := by
  obtain ⟨i,hit,more⟩ := Option.bind_eq_some_iff.mp row
  obtain ⟨op,_,eq⟩ := Option.bind_eq_some_iff.mp more
  split at eq
  · rename_i same
    obtain ⟨n,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    cases op with
    | binary d t inf a b op =>
      simp only [applyOp] at run
      split at run
      · contradiction
      obtain ⟨_,ra,next⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_,rb,eq⟩ := Option.bind_eq_some_iff.mp next
      cases eq
      exact binary_failure (s := state l x s) (op := op) (inf := inf) (d := d) hit same
        (state_word (num_read ra) l x) (state_word (num_read rb) l x)
        (valid _ _ (num_read ra)) (valid _ _ (num_read rb)) bad w
    | cast d t u r =>
      obtain ⟨a,ra,eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq
      have raw : a.eval x < 2^t.bits := valid _ _ (num_read ra)
      simp only [passes] at bad
      split at bad
      · rename_i lt
        obtain ⟨lt,rfl⟩ := lt
        have src : t = .u64 := by cases t <;> first | rfl | contradiction
        subst t
        refine .inr (.inr ⟨state l x s,w,i,.start,hit,?_⟩)
        rw [← same]
        exact .high (state_word (num_read ra) l x) raw
          (Nat.le_of_not_gt (of_decide_eq_false bad))
      · contradiction
    | literal =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp run
      split at eq <;> cases eq; contradiction
    | ret =>
      rw [applyOp] at run
      split at run <;> obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp run <;> cases eq
    | copy | invert | branch =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq <;> contradiction
    | _ => cases run <;> contradiction
  · contradiction

theorem walk_fault {w : World} (ok : walk p l depth budget s = some (t,left))
    (h : Valid x s) (bad : observe w.mode x t = .fault) :
    Failed p (.run (state l x s),w) := by
  induction depth generalizing budget s t left with
  | zero => contradiction
  | succ depth ih =>
    cases budget with
    | zero => contradiction
    | succ budget =>
      obtain ⟨⟨next,o⟩,row,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨i,hit,law⟩ := step_sound row h w
      cases next with
      | advance u g =>
        obtain ⟨⟨tail,n⟩,more,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        cases pass : passes x g with
        | false => exact failure row h pass w
        | true =>
          obtain ⟨valid,move⟩ := law pass
          apply Failed.prepend hit w move
          apply ih more valid
          cases g with
          | none => exact bad
          | some c =>
            change c.eval x = true at pass
            simpa only [check,observe,pass,ite_true] using bad
      | fork c y n =>
        obtain ⟨⟨yes,b⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨⟨no,r⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        apply Failed.prepend hit w law
        rw [observe] at bad
        split at bad
        · next choose => rw [ite_eq_left choose]; exact ih first h bad
        · next skip => rw [ite_eq_right skip]; exact ih second h bad
      | returned => cases eq; contradiction
      | trap k =>
        cases eq
        have trap : terminalExit p w.mode (state l x s) k o = .trap k o := by
          by_cases req : k = 4
          · cases mode : w.mode <;> simp [mode,observe,req] at bad
            simp [terminalExit,state,req]
          · simp [terminalExit,req]
        rw [Next.Sound,trap] at law
        exact .inl ⟨k,o,.prepend hit w law .done⟩

theorem reconstructed (ok : reconstruct m l fuel = some t) (localFrame : m.frames.length ≤ 1)
    (h : InBounds (l.params.map Prod.snd) x) (mode : Mode) :
    match observe mode x t with
    | .returned n => Execution m.image.code (start l x mode) (.returned (.word n))
    | .denied => Execution m.image.code (start l x mode) .denied
    | .fault => Failed m.image.code (start l x mode) := by
  cases obs : observe mode x t with
  | returned | denied => exact reconstruct_sound ok h (by rw [obs]; rfl)
  | fault =>
    rw [reconstruct,ite_eq_left localFrame] at ok
    obtain ⟨⟨_,_⟩,run,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact walk_fault (w := {memory := .empty,mode}) run (initial_valid h) obs

end Oath.BIR.Generic.Scalar
