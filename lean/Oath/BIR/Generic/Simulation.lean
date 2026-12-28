import Oath.BIR.Generic.Reconstruct

/- A symbolic slot denotes a raw word in the actual frame. Bounds hold
   along the selected path only: no premise about a skipped guard, branch
   or the arithmetic performed there is needed. -/
namespace Oath.BIR.Generic.Scalar
set_option backward.match.sparseCases false

def state (l : Layout) (x : Inputs) (s : Store) : State :=
  ⟨l.entry,⟨s.block,s.pc,fun j => (s.get j).map fun v => .word (v.eval x)⟩,[]⟩

def Valid (x : Inputs) (s : Store) :=
  ∀ j v, s.get j = some v → v.Valid x

theorem state_write (l x s d v k) :
    state l x (s.write d v k) = (state l x s).write d (.word (v.eval x)) k := by
  unfold state Stack.write Frame.write
  congr 2
  funext i
  by_cases dst : i = d <;> by_cases kill : some i = k <;> simp [dst,kill]

theorem Valid.write (h : Valid x s) (hv : v.Valid x) (d k) :
    Valid x (s.write d v k) := by
  intro j u read
  simp only [Frame.write] at read
  split at read
  · cases read; exact hv
  · split at read
    · contradiction
    · exact h _ _ read

theorem Valid.drop (h : Valid x s) (i : Nat) : Valid x (dropSlot s i) := by
  intro j u read
  simp only [dropSlot] at read
  split at read
  · contradiction
  · exact h _ _ read

theorem state_drop (l x s i) : state l x (dropSlot s i) = release (state l x s) i := by
  unfold state release dropSlot
  congr 2
  funext j
  by_cases dst : j = .slot i <;> simp [dst]

theorem num_read {s : Store} (h : readNum s t r = some a) :
    s.get (.reg r) = some (.num t a) := by
  obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp h
  cases v with
  | bit => contradiction
  | num u b =>
    change (if u = t then some b else none) = some a at eq
    split at eq
    · cases eq; subst u; exact hv
    · contradiction

theorem bit_read {s : Store} (h : readBit s r = some b) :
    s.get (.reg r) = some (.bit b) := by
  obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp h
  cases v <;> cases eq; exact hv

theorem state_word (read : s.get (.reg r) = some v) (l x) :
    word (state l x s) r = some (v.eval x) := by
  simp [state,word,read]

private theorem cast_pass {t u : Ty} {x : Inputs} {a : Num} (ha : a.eval x < 2^t.bits)
    (pass : passes x (cast t u a).2) :
    (cast t u a).1.Valid x ∧ (cast t u a).1.eval x = a.eval x % 2^u.width := by
  have raw : a.eval x < 2^t.width := (Legacy.profile ha).1
  have low : (cast t u a).1.eval x = a.eval x % 2^u.width := by
    simp only [cast,Register.eval]
    split
    · rfl
    · next ge =>
      exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le raw
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt ge)))).symm
  refine ⟨?_,low⟩
  change (cast t u a).1.eval x < 2^u.bits
  by_cases signed : u = .i64
  · by_cases less : u.bits < t.bits
    · simp only [cast,ite_eq_left (And.intro less signed),passes,Option.map_some,Option.getD_some,
        Pred.eval,decide_eq_true_eq] at pass
      exact pass
    · rw [low]
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt less)))
  · rw [low,Ty.bits,ite_eq_right signed]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem binary_step {s : State} {t : Ty} {a b : Num} {x : Inputs}
    (ha : a.eval x < 2^t.bits) (hb : b.eval x < 2^t.bits)
    (ra : word s i = some (a.eval x)) (rb : word s j = some (b.eval x))
    (ok : allowed t op) (pass : passes x (binary t a b op).2)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) (o : Origin) (inf : Bool) :
    let v := (binary t a b op).1
    v.Valid x ∧ execute p mode s m {action := Legacy.action d t inf i j op,origin := o} =
      .tick (.run (write s d (v.eval x))) m := by
  obtain ⟨small,shared,eq⟩ := binary_pass ha ok pass inf o
  have h := Legacy.binary ha hb shared ra rb p mode m d o inf (fun n => .stop (.normal n))
  rw [eq] at h
  refine ⟨small,?_⟩
  generalize execute .. = packet at h ⊢
  cases h
  rfl

def Next.Sound (p : Code) (l : Layout) (x : Inputs) (s : Store) (w : World) (o : Origin)
    (packet : Packets.Op (.run (state l x s))) : Next → Prop
  | .advance t g => passes x g → Valid x t ∧ packet = .tick (.run (state l x t)) w.memory
  | .fork c y n => packet = .tick (.run ((state l x s).goto (if c.eval x then y else n))) w.memory
  | .returned a => packet = finish (state l x s) w.memory (.returned (.word (a.eval x)))
  | .trap k => packet = finish (state l x s) w.memory (terminalExit p w.mode (state l x s) k o)

theorem apply_sound {op : Operation} (ok : applyOp l s op = some next) (h : Valid x s)
    (p : Code) (w : World) (o : Origin) :
    Next.Sound p l x s w o
      (execute p w.mode (state l x s) w.memory {action := op.action,origin := o}) next := by
  cases op with
  | literal d v =>
    obtain ⟨t,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq
    · next bound =>
      cases eq
      intro _
      rw [state_write]
      have lit : t = .bool → (v == 1).toNat = v := by
        rintro rfl
        cases v with
        | zero => rfl
        | succ v =>
          have one : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ bound))
          subst v; rfl
      constructor
      · apply h.write
        split
        · exact trivial
        · exact bound
      · split
        · next bit => simp only [Register.eval,Pred.eval,lit bit]; rfl
        · rfl
    · contradiction
  | copy d r take =>
    obtain ⟨v,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro _
    refine ⟨h.write (h _ _ read) _ _,?_⟩
    rw [state_write]
    simp [execute,Operation.action,state,read]
  | drop i =>
    cases ok
    intro _
    exact ⟨h.drop _,by rw [state_drop]; rfl⟩
  | invert d r =>
    obtain ⟨b,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro _
    have bit : (b.eval x).toNat < 2^1 := by cases b.eval x <;> decide
    have src := operand_iff.mpr ⟨state_word (bit_read read) l x,bit⟩
    refine ⟨h.write (v := .bit b.invert) trivial _ _,?_⟩
    rw [state_write]
    simp only [Operation.action,execute,src,Register.eval,Pred.invert_eval]
    cases b.eval x <;> rfl
  | cast d t u r =>
    obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    intro pass
    have ha : a.eval x < 2^t.bits := h _ _ (num_read read)
    obtain ⟨small,value⟩ := cast_pass ha pass
    refine ⟨h.write small _ _,?_⟩
    simp only [cast] at value
    rw [state_write,value]
    exact (Legacy.cast (u := u) ha (state_word (num_read read) l x) p w.mode w.memory d).1
  | binary d t inf i j op =>
    simp only [applyOp] at ok
    split at ok
    · contradiction
    · next allowedOp =>
      obtain ⟨a,ra,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨b,rb,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      intro pass
      have ha : a.eval x < 2^t.bits := h _ _ (num_read ra)
      have hb : b.eval x < 2^t.bits := h _ _ (num_read rb)
      obtain ⟨small,value⟩ := binary_step ha hb (state_word (num_read ra) l x)
        (state_word (num_read rb) l x) (op := op) (by simpa using allowedOp) pass p w.mode w.memory d o inf
      exact ⟨h.write small _ _,by rw [state_write]; exact value⟩
  | jump => cases ok; exact fun _ => ⟨h,rfl⟩
  | branch c y n =>
    obtain ⟨b,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have src : word (state l x s) c = some (b.eval x).toNat := state_word (bit_read read) l x
    simp only [Next.Sound,execute,Operation.action,src]
    cases b.eval x <;> rfl
  | ret r =>
    obtain ⟨a,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp only [Next.Sound,execute,Operation.action,state,num_read read,Option.map_some]
    rfl
  | trap => cases ok; rfl

theorem step_sound (ok : step p l s = some (next,o)) (h : Valid x s) (w : World) :
    ∃ i, fetch p (point (state l x s)) = some i ∧
      Next.Sound p l x s w o (execute p w.mode (state l x s) w.memory i) next := by
  obtain ⟨i,hit,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨op,_,eq⟩ := Option.bind_eq_some_iff.mp more
  split at eq
  · next same =>
    obtain ⟨n,run,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    refine ⟨i,hit,?_⟩
    have law := apply_sound run h p w i.origin
    rw [same] at law
    exact law
  · contradiction

-- Fault is not a successful summary of any exit. A failing guard can
-- represent a trap, a proof gap or departure from the signed profile.
def Answers : Answer → Exit → Prop
  | .returned n,e => e = .returned (.word n)
  | .denied,e => e = .denied
  | .fault,_ => False

theorem check_pass (ok : Answers (observe mode x (check k g t)) e) :
    passes x g ∧ Answers (observe mode x t) e := by
  cases g with
  | none => exact ⟨rfl,ok⟩
  | some c =>
    simp only [check,observe] at ok
    split at ok
    · exact ⟨by assumption,ok⟩
    · contradiction

theorem walk_sound {w : World} (ok : walk p l depth budget s = some (t,left))
    (h : Valid x s) (answer : Answers (observe w.mode x t) e) :
    Execution p (.run (state l x s),w) e := by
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
        obtain ⟨pass,rest⟩ := check_pass answer
        obtain ⟨valid,move⟩ := law pass
        exact .prepend hit w move (ih more valid rest)
      | fork c y n =>
        obtain ⟨⟨yes,b⟩,first,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨⟨no,r⟩,second,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        simp only [observe] at answer
        simp only [Next.Sound] at law
        apply Execution.prepend hit w law
        split at answer
        · next choose => rw [ite_eq_left choose]; exact ih first h answer
        · next skip => rw [ite_eq_right skip]; exact ih second h answer
      | returned a =>
        cases eq
        change e = .returned (.word (a.eval x)) at answer
        subst e
        exact .prepend hit w law .done
      | trap k =>
        cases eq
        simp only [observe] at answer
        split at answer
        · next denied =>
          have stop := (entry_denied p w.mode (state l x s) k o).mpr ⟨denied.1,rfl,denied.2.2⟩
          change e = .denied at answer
          rw [answer,← stop]
          exact .prepend hit w law .done
        · contradiction

def InBounds (ts : List Ty) (x : Inputs) :=
  ∀ i t, V31.nth ts i = some t → x i < 2^t.bits

private theorem slots_valid {ps : List (Nat × Ty)} (x : Inputs) (n : Nat)
    (h : ∀ i t, V31.nth (ps.map Prod.snd) i = some t → x (n+i) < 2^t.bits)
    (read : slots ps n j = some v) : v.Valid x := by
  induction ps generalizing n with
  | nil => contradiction
  | cons pair ps ih =>
    obtain ⟨slot,t⟩ := pair
    rw [slots] at read
    split at read
    · cases read; exact h 0 t rfl
    · refine ih (n+1) ?_ read
      intro i u get
      rw [Nat.add_right_comm,Nat.add_assoc]
      exact h (i+1) u get

theorem initial_valid (h : InBounds (l.params.map Prod.snd) x) :
    Valid x (initial l) := by
  intro j v read
  cases j with
  | reg => contradiction
  | slot i =>
    exact slots_valid (ps := l.params) (j := i) x 0 (by simpa only [InBounds,Nat.zero_add] using h) read

def start (l : Layout) (x : Inputs) (mode : Mode) : Config :=
  (.run (state l x (initial l)),{memory := .empty,mode})

theorem reconstruct_sound (ok : reconstruct m l fuel = some t)
    (h : InBounds (l.params.map Prod.snd) x) (answer : Answers (observe mode x t) e) :
    Execution m.image.code (start l x mode) e := by
  obtain ⟨⟨t,left⟩,walk,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact walk_sound (w := {memory := .empty,mode}) walk (initial_valid h) answer

end Oath.BIR.Generic.Scalar
