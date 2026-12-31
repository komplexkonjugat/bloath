import OathKernel.Schedules

/- A choice at the first event can guess the second. This suffices for
   every individual stream, but an opponent playing against the choice
   can immediately ask for the other bit. Finite countdowns have a
   separate purpose: they can answer arbitrary finite games. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 600000

inductive Entry (X : Type) where
  | start (x : X)
  | play (x : X)
  | guess (b : Bool)
  | free
  | count (n : Nat)

variable {X : Type} {s : Board X Bool} {x : X} {d : Nat → Prop} {n : Nat}

def wrapper (s : Board X Bool) (d : Nat → Prop) : Board (Entry X) Bool
  | .start x, _, y => y = .play x ∨ (∃ b, y = .guess b) ∨ ∃ n, d n ∧ y = .count n
  | .play x, b, y => ∃ z, s x b z ∧ y = .play z
  | .guess a, b, y => b = a ∧ y = .free
  | .free, _, y => y = .free
  | .count 0, _, _ => False
  | .count (n+1), _, y => y = .count n

theorem guess_loses (b : Bool) : ¬Plays (wrapper s d) 1 (.guess b) := by
  intro h
  obtain ⟨_,⟨bad,_⟩,_⟩ := plays_step.mp h (!b)
  cases b <;> contradiction

theorem count_exact (n m : Nat) : Plays (wrapper s d) n (.count m) ↔ n ≤ m := by
  induction n generalizing m with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => True.intro⟩
  | succ n ih =>
    rw [plays_step]
    cases m with
    | zero =>
      refine ⟨fun h => ?_,fun h => (Nat.not_lt_zero _ h).elim⟩
      obtain ⟨_,f,_⟩ := h false
      contradiction
    | succ m =>
      constructor
      · intro h
        obtain ⟨_,rfl,u⟩ := h false
        exact Nat.succ_le_succ ((ih _).mp u)
      exact fun q _ => ⟨_,rfl,(ih _).mpr (Nat.le_of_succ_le_succ q)⟩

theorem play_exact (s : Board X Bool) (d : Nat → Prop) (x : X) :
    Win (wrapper s d) (.play x) ↔ Win s x := by
  constructor
  · intro h
    refine win_by (P := fun y => Win (wrapper s d) (.play y)) ?_ h
    intro y p b
    obtain ⟨_,⟨z,t,rfl⟩,q⟩ := win_step.mp p b
    exact ⟨z,t,q⟩
  intro h
  refine win_by (P := fun y => ∃ v, Win s v ∧ y = Entry.play v) ?_ ⟨x,h,rfl⟩
  rintro _ ⟨v,p,rfl⟩ b
  obtain ⟨z,t,q⟩ := win_step.mp p b
  exact ⟨_,⟨z,t,rfl⟩,z,q,rfl⟩

theorem wrapper_exact (s : Board X Bool) (d : Nat → Prop) (x : X) :
    Win (wrapper s d) (.start x) ↔ Win s x := by
  rw [win_step]
  constructor
  · intro h
    obtain ⟨_,e,q⟩ := h false
    rcases e with rfl|⟨b,rfl⟩|⟨n,_,rfl⟩
    · exact (play_exact ..).mp q
    · exact (guess_loses _ (Viable.all q 1)).elim
    exact (Nat.not_succ_le_self n ((count_exact ..).mp (Viable.all q (n+1)))).elim
  exact fun h _ => ⟨_,.inl rfl,(play_exact ..).mpr h⟩

theorem play_rounds (s : Board X Bool) (d : Nat → Prop) (x : X) (n : Nat) :
    Plays (wrapper s d) n (.play x) ↔ Plays s n x := by
  induction n generalizing x with
  | zero => exact .rfl
  | succ n ih =>
    rw [plays_step,plays_step]
    constructor
    · intro h a
      obtain ⟨_,⟨z,t,rfl⟩,q⟩ := h a
      exact ⟨_,t,(ih _).mp q⟩
    intro h a
    obtain ⟨_,t,q⟩ := h a
    exact ⟨_,⟨_,t,rfl⟩,(ih _).mpr q⟩

theorem wrapper_finite (s : Board X Bool) (x : X) :
    (∀ n, Plays (wrapper s (fun _ => False)) n (.start x)) ↔ ∀ n, Plays s n x := by
  constructor
  · intro h n
    obtain ⟨_,e,q⟩ := plays_step.mp (h (n+2)) false
    rcases e with rfl|⟨b,rfl⟩|⟨_,f,_⟩
    · exact Horizon.drop ((play_rounds ..).mp q)
    · exact (guess_loses _ (Horizon.shorten (Nat.succ_le_succ (Nat.zero_le _)) q)).elim
    contradiction
  intro h n
  cases n with
  | zero => exact True.intro
  | succ n => exact plays_step.mpr (fun _ => ⟨_,.inl rfl,(play_rounds ..).mpr (h n)⟩)

theorem all_rounds (s : Board X Bool) (x : X) (n : Nat) :
    Plays (wrapper s (fun _ => True)) n (.start x) := by
  cases n with
  | zero => exact True.intro
  | succ n =>
    exact plays_step.mpr fun _ =>
      ⟨_,.inr (.inr ⟨n,True.intro,rfl⟩),(count_exact ..).mpr (Nat.le_refl n)⟩

variable {S : System X Bool Unit} {D : Schedule (Entry X)}

def forecast (x : X) (a : Nat → Bool) : Nat → Entry X
  | 0 => .start x
  | 1 => .guess (a 1)
  | _+2 => .free

theorem Schedule.presents.streams (p : D.presents (wrapper s d)) (x : X) (a : Nat → Bool) :
    Streams D.raw (.start x,0) a := by
  refine ⟨fun i y => y = (forecast x a i,0),rfl,?_⟩
  rintro i _ rfl
  have hop : wrapper s d (forecast x a i) (a i) (forecast x a (i+1)) := by
    match i with
    | 0 => exact .inr (.inl ⟨_,rfl⟩)
    | 1 => exact ⟨rfl,rfl⟩
    | _+2 => rfl
  obtain ⟨n,u⟩ := p.path hop
  exact ⟨_,n,u,rfl⟩

def prepend (b : Bool) (a : Nat → Bool) : Nat → Bool
  | 0 => b
  | n+1 => a n

def periodicTail : List Bool → Nat → Bool
  | [] => fun _ => false
  | b::w => prepend b (periodicTail w)

theorem Streams.tail {a : Nat → Bool} (h : Streams S x a) :
    ∃ y n, Path S x n [a 0] y ∧ Streams S y (fun i => a (i+1)) := by
  obtain ⟨P,u,b⟩ := h
  obtain ⟨y,n,p,q⟩ := b 0 x u
  exact ⟨y,n,p,fun i => P (i+1),q,fun i z => b (i+1) z⟩

theorem stream_prefix (w : List Bool) (p : Streams S x (periodicTail w)) :
    ∃ y n, Path S x n w y := by
  induction w generalizing x with
  | nil => exact ⟨_,_,.nil⟩
  | cons b w ih =>
    obtain ⟨y,n,h,q⟩ := p.tail
    obtain ⟨z,m,g⟩ := ih (x := y) q
    exact ⟨z,_,h.join g⟩

theorem stream_never_stops {a : Nat → Bool} (p : Streams S x a) (h : Stops S x) : False := by
  have e := stops_later h
  clear h
  induction e generalizing a with
  | intro x _ ih =>
    obtain ⟨y,n,t,q⟩ := p.tail
    cases n with
    | zero => have bad := t.zero.2; contradiction
    | succ n => exact ih _ ⟨n,_,t⟩ q

theorem broadcast_visible {u : Unit} (h : Diverges broadcast u) : False := by
  obtain ⟨_,p,g⟩ := h
  obtain ⟨_,_,q,_⟩ := g _ p
  generalize e : ([] : List Bool) = w at q
  cases q with
  | cons h _ =>
    obtain ⟨a,r⟩ := h
    rw [r] at e
    contradiction

theorem Schedule.presents.behavior (p : D.presents (wrapper s d)) (x : X) :
    Behavior D.raw broadcast Eq (.start x,0) () := by
  constructor
  · intro w o _
    obtain ⟨y,n,t⟩ := stream_prefix w (p.streams x _)
    exact ⟨o,⟨y,n,t,True.intro⟩,rfl⟩
  · exact fun _ _ _ _ _ => .inl ⟨(),True.intro⟩
  · exact fun h => (stream_never_stops (p.streams x (fun _ => false)) h).elim
  · exact fun _ _ _ _ h => (broadcast_visible h).elim
  exact fun a _ => p.streams x a

end OathKernel
