import Init

/-!
jimmystridh/claude-agents-sdk-blood at 0b8a24e, transport.blood:343-386.
Indices below are natural numbers; the source buffer length must fit u64.
The outer Option records a failed subtraction, slice or cursor bound.
The inner Option of next_line distinguishes an incomplete line from a line.

There are three program points. A successful next_line may leave further
lines in the buffer. At compact entry the search has run to the end. At
the pipe reads (transport.blood:192,276) the buffer is new, cleared, or
already compacted. Two file readers also pass `mut framer.pending` to
`Fs.read_at`: session_import.blood:40 and session_files.blood:156. Both
drain `next_line` before the next read. Only `pending` is borrowed for
writing. The prefix obligation applies on every exit, including errors.
Blood 0.0.28 documents an unchanged buffer on timeout for both pipe reads
(std/sys/process/capture.blood:565-585) and on failure for `read_at`
(std/sys/fs.blood:211-214). These external contracts are assumptions here.

`Reach` conservatively overapproximates the source protocol: for example,
it permits any prefix-preserving extension at a zero start, independently
of the caller's control flow. `Hidden pack view ↔ Explicit pack view (Reach pack)`
is a meta-level equivalence about Lean predicates. For object-language
existential hiding on a fixed statement, see `service_build` and `fanout_controls`.
-/
namespace OathKernel.LineFramer

set_option backward.match.sparseCases false
set_option maxHeartbeats 850000

abbrev Buffer := List UInt8
def LF : UInt8 := 10

structure State where
  pending : Buffer
  start : Nat
  scanned : Nat
  deriving DecidableEq

def new : State := ⟨[],0,0⟩
def unread (f : State) := f.pending.drop f.start
def cursor (f : State) := f.scanned - f.start
def Abs (f : State) := (unread f,cursor f)

def Stable (f : State) :=
  f.start ≤ f.scanned ∧ f.scanned ≤ f.pending.length ∧
  LF ∉ (unread f).take (cursor f)

def Entry (R : State → Prop) (f : State) :=
  R f ∧ (0 < f.start → f.scanned = f.pending.length)

def I := Entry Stable

def waiting (f : State) : Option Nat :=
  if f.start ≤ f.pending.length then some (f.pending.length - f.start) else none

def callout (f : State) (returned : Buffer) := {f with pending := returned}
def append (f : State) (bs : Buffer) := callout f (f.pending ++ bs)
def AppendOnly (old returned : Buffer) := ∃ bs, returned = old ++ bs

def take_rest (f : State) : Option (Buffer × State) :=
  if f.start ≤ f.pending.length then some (unread f,new) else none

abbrev Pack := State → Option State

def repack (progress : Buffer → Nat) (f : State) : Option State :=
  if f.start = 0 then some f else
    (take_rest f).map fun (rest,g) => {g with pending := rest, scanned := progress rest}

def compact : Pack := repack List.length
def rescan : Pack := repack (fun _ => 0)

def seek : Buffer → Option Nat
  | [] => none
  | b::bs => if b = LF then some 0 else (seek bs).map Nat.succ

def endState (f : State) := {f with scanned := f.pending.length}
def after (f : State) (i : Nat) : State := ⟨f.pending,i+1,i+1⟩

def nextWith (pack : Pack) (f : State) : Option (Option Buffer × State) :=
  if f.start ≤ f.scanned ∧ f.scanned ≤ f.pending.length then
    match seek (f.pending.drop f.scanned) with
    | none => (pack (endState f)).map fun g => (none,g)
    | some n =>
      let i := f.scanned + n
      if i < f.pending.length then some (some ((unread f).take (i-f.start)),after f i)
      else none
  else none

def next_line := nextWith compact

-- This reference reader starts at the first unread byte on every call.
def readLine (xs : Buffer) : Option Buffer × Buffer :=
  match seek xs with
  | none => (none,xs)
  | some i => (some (xs.take i),xs.drop (i+1))

variable {f g : State} {xs ys : Buffer} {i n : Nat}

theorem Stable.bound (h : Stable f) : f.start ≤ f.pending.length :=
  Nat.le_trans h.1 h.2.1

theorem Stable.wait (h : Stable f) : waiting f = some (unread f).length := by
  rw [waiting,ite_eq_left h.bound,unread,List.length_drop]

theorem Stable.rest (h : Stable f) : take_rest f = some (unread f,new) :=
  ite_eq_left h.bound

theorem fresh (xs : Buffer) : Stable ⟨xs,0,0⟩ :=
  ⟨Nat.le_refl _,Nat.zero_le _,List.not_mem_nil⟩

theorem Stable.atZero (h : Stable f) (s : f.start = 0) : I f :=
  ⟨h,fun lt => False.elim (Nat.ne_of_lt lt s.symm)⟩

theorem take_prefix (xs ys : Buffer) (h : n ≤ xs.length) :
    (xs ++ ys).take n = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons a xs => exact congrArg (List.cons a) (ih xs (Nat.le_of_succ_le_succ h))

theorem append_ready (h : Stable f) (s : f.start = 0) (bs : Buffer) :
    I (append f bs) ∧ unread (append f bs) = unread f ++ bs := by
  obtain ⟨p,start,k⟩ := f
  change start = 0 at s
  subst start
  obtain ⟨_,bound,clean⟩ := h
  change k ≤ p.length at bound
  refine ⟨Stable.atZero ⟨Nat.zero_le _,?_,?_⟩ rfl,rfl⟩
  · change k ≤ (p ++ bs).length
    rw [List.length_append]
    exact Nat.le_trans bound (Nat.le_add_right ..)
  change LF ∉ (p ++ bs).take k
  rw [take_prefix p bs bound]
  exact clean

theorem callout_preserves (h : I f) (s : f.start = 0) (ext : AppendOnly f.pending ys) :
    I (callout f ys) ∧ ∃ bs, ys = f.pending ++ bs ∧ unread (callout f ys) = unread f ++ bs := by
  obtain ⟨bs,rfl⟩ := ext
  exact ⟨(append_ready h.1 s bs).1,bs,rfl,(append_ready h.1 s bs).2⟩

theorem seek_none : seek xs = none ↔ LF ∉ xs := by
  induction xs with
  | nil => exact iff_of_true rfl List.not_mem_nil
  | cons b bs ih =>
    rw [seek,List.mem_cons]
    split
    next eq =>
      exact ⟨fun h => by contradiction,fun h => False.elim (h (.inl eq.symm))⟩
    next ne =>
      rw [or_iff_right (Ne.symm ne),← ih]
      cases seek bs with
      | none => exact Iff.rfl
      | some => exact ⟨fun h => by contradiction,fun h => by contradiction⟩

theorem seek_found (e : seek xs = some n) :
    n < xs.length ∧ ∃ tail, xs.drop n = LF::tail := by
  induction xs generalizing n with
  | nil => contradiction
  | cons b bs ih =>
    rw [seek] at e
    split at e
    next eq =>
      cases e; subst b
      exact ⟨Nat.zero_lt_succ _,bs,rfl⟩
    obtain ⟨k,p,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨lt,t⟩ := ih p
    exact ⟨Nat.succ_lt_succ lt,t⟩

theorem skip_clean (bound : i ≤ xs.length) (clean : LF ∉ xs.take i) :
    seek xs = (seek (xs.drop i)).map (fun n => i+n) := by
  induction i generalizing xs with
  | zero => cases e : seek xs <;> simp only [List.drop_zero,e,Option.map,Nat.zero_add]
  | succ i ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ bound)
    | cons b bs =>
      have ne : b ≠ LF := fun e => clean (List.mem_cons.mpr (.inl e.symm))
      have tail := ih (xs := bs) (Nat.le_of_succ_le_succ bound)
        (fun p => clean (List.mem_cons_of_mem _ p))
      rw [seek,ite_eq_right ne,tail,List.drop_succ_cons]
      cases seek (bs.drop i) <;> simp only [Option.map,Nat.succ_add]

theorem Stable.search (h : Stable f) :
    seek (unread f) = (seek (f.pending.drop f.scanned)).map (fun n => cursor f+n) := by
  have room : cursor f ≤ (unread f).length := by
    rw [unread,List.length_drop]
    exact Nat.sub_le_sub_right h.2.1 _
  rw [skip_clean room h.2.2]
  have suffix : (unread f).drop (cursor f) = f.pending.drop f.scanned := by
    rw [unread,cursor,List.drop_drop,Nat.add_sub_of_le h.1]
  rw [suffix]

theorem compact_entry (h : Stable f) (done : seek (f.pending.drop f.scanned) = none) :
    I (endState f) := by
  have clean := h.search
  rw [done] at clean
  refine ⟨⟨h.bound,Nat.le_refl _,?_⟩,fun _ => rfl⟩
  change LF ∉ (unread f).take (f.pending.length-f.start)
  rw [unread,← List.length_drop,List.take_length]
  exact seek_none.mp clean

theorem scan_bounds (h : Stable f) (e : seek (f.pending.drop f.scanned) = some n) :
    f.start ≤ f.scanned+n ∧ f.scanned+n < f.pending.length := by
  have lt := (seek_found e).1
  rw [List.length_drop] at lt
  have sum := Nat.add_lt_add_left lt f.scanned
  rw [Nat.add_sub_of_le h.2.1] at sum
  exact ⟨Nat.le_trans h.1 (Nat.le_add_right ..),sum⟩

theorem increment_fits (h : Stable f) (fits : f.pending.length < 2^64)
    (e : seek (f.pending.drop f.scanned) = some n) : f.scanned+n+1 < 2^64 :=
  Nat.lt_of_le_of_lt (scan_bounds h e).2 fits

-- The stronger witness records that a positive start follows a consumed LF.
def Aligned (f : State) :=
  f.start = 0 ∨ ∃ i tail, f.start = i+1 ∧ f.pending.drop i = LF::tail
def History (f : State) := Stable f ∧ Aligned f

theorem after_hit (h : Stable f) (e : seek (f.pending.drop f.scanned) = some n) :
    History (after f (f.scanned+n)) := by
  obtain ⟨_,tail,x⟩ := seek_found e
  rw [List.drop_drop] at x
  refine ⟨⟨Nat.le_refl _,(scan_bounds h e).2,?_⟩,.inr ⟨_,tail,rfl,x⟩⟩
  rw [cursor,after]
  simp only [Nat.sub_self,List.take_zero]
  exact List.not_mem_nil

variable {O : Type}

def Packs (pack : Pack) (view : State → O) :=
  ∀ f, I f → ∃ g, pack f = some g ∧ g.start = 0 ∧ Stable g ∧
    unread g = unread f ∧ view g = view f

theorem compact_exact : Packs compact Abs := by
  intro f h
  by_cases zero : f.start = 0
  · exact ⟨f,by rw [compact,repack,ite_eq_left zero],zero,h.1,rfl,rfl⟩
  have done := h.2 (Nat.pos_of_ne_zero zero)
  have eq : cursor f = (unread f).length := by rw [cursor,done,unread,List.length_drop]
  have clean := h.1.2.2
  rw [eq] at clean
  refine ⟨⟨unread f,0,(unread f).length⟩,?_,rfl,⟨Nat.zero_le _,Nat.le_refl _,clean⟩,
    rfl,congrArg (Prod.mk (unread f)) eq.symm⟩
  rw [compact,repack,ite_eq_right zero,h.1.rest]; rfl

theorem rescan_lines : Packs rescan unread := by
  intro f h
  by_cases zero : f.start = 0
  · exact ⟨f,by rw [rescan,repack,ite_eq_left zero],zero,h.1,rfl,rfl⟩
  refine ⟨⟨unread f,0,0⟩,?_,rfl,fresh _,rfl,rfl⟩
  rw [rescan,repack,ite_eq_right zero,h.1.rest]; rfl

def Reads (pack : Pack) (R : State → Prop) (f : State) :=
  ∃ line g, nextWith pack f = some (line,g) ∧ R g ∧
    (line,unread g) = readLine (unread f) ∧ (line = none → g.start = 0)

variable {pack : Pack} {view : State → O}

theorem next_correct (ok : Packs pack view) (h : Stable f) : Reads pack History f := by
  unfold Reads nextWith
  rw [ite_eq_left ⟨h.1,h.2.1⟩,readLine,h.search]
  cases e : seek (f.pending.drop f.scanned) with
  | none =>
    obtain ⟨g,p,zero,safe,u,_⟩ := ok _ (compact_entry h e)
    refine ⟨none,g,by simp only [p,Option.map_some],⟨safe,.inl zero⟩,?_,fun _ => zero⟩
    exact congrArg (Prod.mk none) u
  | some n =>
    have lt := (scan_bounds h e).2
    have eq : f.scanned+n-f.start = cursor f+n := by
      rw [Nat.add_comm f.scanned,Nat.add_sub_assoc h.1,Nat.add_comm n]; rfl
    have rest : unread (after f (f.scanned+n)) = (unread f).drop (cursor f+n+1) := by
      change f.pending.drop (f.scanned+n+1) = (f.pending.drop f.start).drop _
      rw [List.drop_drop,← Nat.add_assoc,← Nat.add_assoc,cursor,Nat.add_sub_of_le h.1]
    refine ⟨some ((unread f).take (cursor f+n)),_,?_,after_hit h e,?_,fun a => by contradiction⟩
    · dsimp only
      rw [ite_eq_left lt,eq]
    exact congrArg (Prod.mk _) rest

/- The explicit interface exposes the representation predicate at every
   method boundary. For R = Stable its compact precondition is exactly I.
   One existential binds R outside all the methods and all future calls. -/
structure Explicit (pack : Pack) (view : State → O) (R : State → Prop) : Prop where
  init : R new
  size : ∀ f, R f → waiting f = some (unread f).length
  receive : ∀ f ys, R f → f.start = 0 → AppendOnly f.pending ys →
    R (callout f ys) ∧ ∃ bs, ys = f.pending ++ bs ∧ unread (callout f ys) = unread f ++ bs
  clear : ∀ f, R f → take_rest f = some (unread f,new)
  exhausted : ∀ f, R f → seek (f.pending.drop f.scanned) = none → Entry R (endState f)
  trim : ∀ f, Entry R f → ∃ g, pack f = some g ∧ g.start = 0 ∧ R g ∧
    unread g = unread f ∧ view g = view f
  pull : ∀ f, R f → Reads pack R f

def Hidden (pack : Pack) (view : State → O) := ∃ R, Explicit pack view R

variable {R : State → Prop}

theorem implement (ok : Packs pack view)
    (safe : ∀ f, R f → Stable f) (closed : ∀ f, History f → R f)
    (finish : ∀ f, R f → Stable (endState f) → R (endState f)) :
    Explicit pack view R := by
  refine ⟨closed _ ⟨fresh _,.inl rfl⟩,fun f h => (safe f h).wait,?_,
    fun f h => (safe f h).rest,?_,?_,?_⟩
  · intro f ys r zero ext
    obtain ⟨inv,more⟩ := callout_preserves ((safe f r).atZero zero) zero ext
    exact ⟨closed _ ⟨inv.1,.inl zero⟩,more⟩
  · intro f r done
    have h := compact_entry (safe f r) done
    exact ⟨finish _ r h.1,h.2⟩
  · intro f h
    obtain ⟨g,e,z,s,u,v⟩ := ok f ⟨safe _ h.1,h.2⟩
    exact ⟨g,e,z,closed _ ⟨s,.inl z⟩,u,v⟩
  intro f r
  obtain ⟨line,g,e,h,t⟩ := next_correct ok (safe _ r)
  exact ⟨line,g,e,closed _ h,t⟩

theorem explicit (ok : Packs pack view) : Explicit pack view Stable :=
  implement ok (fun _ h => h) (fun _ h => h.1) (fun _ _ h => h)

theorem stronger (ok : Packs pack view) : Explicit pack view History :=
  implement ok (fun _ h => h.1) (fun _ h => h) (fun _ h s => ⟨s,h.2⟩)

-- Clients may follow any finite sequence of these operations. The two
-- internal steps expose exactly the exhausted search and its compaction.
inductive Reach (pack : Pack) : State → Prop where
  | init : Reach pack new
  | receive {f : State} {ys : Buffer} : Reach pack f → f.start = 0 → AppendOnly f.pending ys →
      Reach pack (callout f ys)
  | exhausted {f : State} : Reach pack f → seek (f.pending.drop f.scanned) = none →
      Reach pack (endState f)
  | trim {f g : State} : Reach pack f → (0 < f.start → f.scanned = f.pending.length) →
      pack f = some g → Reach pack g
  | pull {f g : State} {line : Option Buffer} : Reach pack f →
      nextWith pack f = some (line,g) → Reach pack g

theorem Explicit.inductive (h : Explicit pack view R) (run : Reach pack f) : R f := by
  induction run with
  | init => exact h.init
  | receive _ zero ext ih => exact (h.receive _ _ ih zero ext).1
  | exhausted _ done ih => exact (h.exhausted _ ih done).1
  | trim _ done result ih =>
    obtain ⟨g,eq,_,r,_⟩ := h.trim _ ⟨ih,done⟩
    cases Option.some.inj (eq.symm.trans result)
    exact r
  | pull _ result ih =>
    obtain ⟨line,g,eq,r,_⟩ := h.pull _ ih
    cases (Prod.mk.inj (Option.some.inj (eq.symm.trans result))).2
    exact r

-- The public conclusion eliminates the chosen invariant completely.
-- Clear returns to init; waiting has no writer effect.
theorem Explicit.client (h : Explicit pack view R) : Explicit pack view (Reach pack) := by
  refine ⟨.init,fun _ r => h.size _ (h.inductive r),?_,
    fun _ r => h.clear _ (h.inductive r),?_,?_,?_⟩
  · intro f ys r zero ext
    exact ⟨.receive r zero ext,(h.receive f ys (h.inductive r) zero ext).2⟩
  · intro f r done
    exact ⟨.exhausted r done,fun _ => rfl⟩
  · intro f entry
    obtain ⟨g,e,z,_,post⟩ := h.trim _ ⟨h.inductive entry.1,entry.2⟩
    exact ⟨g,e,z,.trim entry.1 entry.2 e,post⟩
  intro f r
  obtain ⟨line,g,e,_,post⟩ := h.pull _ (h.inductive r)
  exact ⟨line,g,e,.pull r e,post⟩

theorem hidden_iff : Hidden pack view ↔ Explicit pack view (Reach pack) :=
  ⟨fun ⟨_,h⟩ => h.client,fun h => ⟨_,h⟩⟩

/- Controls on the sampled methods. -/
theorem malformed :
    let f : State := ⟨[],1,0⟩
    ¬I f ∧ waiting f = none ∧ take_rest f = none ∧ compact f = none :=
  ⟨fun h => Nat.not_lt_zero 0 h.1.1,rfl,rfl,rfl⟩

def twoLines : State := ⟨[97,10,98,10],2,2⟩

theorem skipped_line :
    next_line (append new [97,10,98,10]) = some (some [97],twoLines) ∧
    History twoLines ∧ ¬I twoLines ∧
    next_line twoLines = some (some [98],⟨[97,10,98,10],4,4⟩) ∧
    compact twoLines = some ⟨[98,10],0,2⟩ ∧
    next_line ⟨[98,10],0,2⟩ = some (none,⟨[98,10],0,2⟩) := by
  refine ⟨rfl,⟨⟨by decide,by decide,List.not_mem_nil⟩,.inr ⟨1,[98,10],rfl,rfl⟩⟩,?_,rfl,rfl,rfl⟩
  intro h
  exact (by decide : (2 : Nat) ≠ 4) (h.2 (by decide))

-- A genuine append can invalidate the last clause of I if performed
-- immediately after emitting a line instead of at a read boundary.
theorem append_needs_boundary :
    let f : State := ⟨[10],1,1⟩
    I f ∧ AppendOnly f.pending (append f [97]).pending ∧ ¬I (append f [97]) := by
  refine ⟨⟨⟨Nat.le_refl _,Nat.le_refl _,List.not_mem_nil⟩,fun _ => rfl⟩,⟨[97],rfl⟩,?_⟩
  intro h
  exact (by decide : (1 : Nat) ≠ 2) (h.2 (by decide))

def partialLine : State := ⟨[97],0,1⟩

theorem destructive_read :
    next_line (append new [97]) = some (none,partialLine) ∧ I partialLine ∧
    ¬AppendOnly partialLine.pending [] ∧ ¬I (callout partialLine []) ∧
    ¬AppendOnly partialLine.pending [LF] ∧ ¬I (callout partialLine [LF]) := by
  refine ⟨rfl,⟨⟨Nat.zero_le _,Nat.le_refl _,?_⟩,fun h => (Nat.not_lt_zero _ h).elim⟩,
    ?_,fun h => Nat.not_lt_zero _ h.1.2.1,?_,fun h => h.1.2.2 List.mem_cons_self⟩
  · intro mem
    exact (by decide : LF ≠ 97) (List.mem_singleton.mp mem)
  · rintro ⟨bs,e⟩
    change [] = (97 : UInt8)::bs at e
    contradiction
  rintro ⟨bs,e⟩
  exact (by decide : LF ≠ 97) (List.cons.inj e).1

theorem witness_swap :
    Explicit compact Abs Stable ∧ Explicit compact Abs History ∧
    (∃ f, Entry Stable f ∧ ¬Entry History f) ∧ Hidden compact Abs ∧
    Explicit compact Abs (Reach compact) := by
  have a := explicit compact_exact
  have b := stronger compact_exact
  refine ⟨a,b,⟨⟨[97],1,1⟩,⟨⟨Nat.le_refl _,Nat.le_refl _,List.not_mem_nil⟩,fun _ => rfl⟩,?_⟩,
    ⟨Stable,a⟩,b.client⟩
  intro h
  rcases h.1.2 with z|⟨i,tail,eq,line⟩
  · exact Nat.succ_ne_zero _ z
  have zero : 0 = i := Nat.succ.inj eq
  subst i
  exact (by decide : (97 : UInt8) ≠ LF) (List.cons.inj line).1

theorem implementation_swap :
    Hidden compact unread ∧ Hidden rescan unread ∧ Hidden compact Abs ∧ ¬Hidden rescan Abs := by
  have pure : Packs compact unread := by
    intro f h
    obtain ⟨g,e,z,s,u,_⟩ := compact_exact f h
    exact ⟨g,e,z,s,u,u⟩
  refine ⟨⟨_,explicit pure⟩,⟨_,explicit rescan_lines⟩,⟨_,explicit compact_exact⟩,?_⟩
  intro h
  -- Read "a\nb", emit "a", exhaust the scan. One byte has been scanned.
  have a : Reach rescan (append new [97,10,98]) :=
    .receive .init rfl ⟨[97,10,98],rfl⟩
  have b : Reach rescan ⟨[97,10,98],2,2⟩ := .pull (line := some [97]) a rfl
  have c := Reach.exhausted b (by rfl)
  obtain ⟨g,e,_,_,_,same⟩ := (hidden_iff.mp h).trim _ ⟨c,fun _ => rfl⟩
  have changed : (⟨[98],0,0⟩ : State) = g := Option.some.inj e
  subst g
  exact (by decide : (0 : Nat) ≠ 1) (congrArg Prod.snd same)

end OathKernel.LineFramer
