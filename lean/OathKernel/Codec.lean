import OathKernel.GraphCheck.Wire

/- Version 1 compact transport. A single tag on the public stream selects
   both row formats. Literal segments, including the detached counts, pass
   through unchanged. Only the fixed pair can enter the graph checker. -/
namespace OathKernel.Codec

open GraphCheck
set_option backward.match.sparseCases false
set_option maxHeartbeats 1200000

inductive Version where
  | C | D

def tag : Version → UInt8
  | .C => 28
  | .D => 29

def positions : Nat → Option Nat
  | 0 | 7 | 8 => some 0
  | 1 | 3 | 4 | 31 => some 1
  | 2 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 18 | 19
  | 33 | 34 | 35 | 36 | 37 | 39 | 40 | 41 => some 3
  | 5 | 17 | 53 => some 7
  | 6 | 20 | 64 | 65 | 66 | 67 | 68 | 71 => some 15
  | 21 => some 31
  | 32 | 38 => some 19
  | 48 | 49 | 50 | 51 | 52 | 56 | 57 => some 23
  | 54 | 55 => some 55
  | 69 | 70 => some 63
  | _ => none

def more (n : Nat) := UInt8.ofNat (128 + n % 128)

def leb (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else if n / 128 < 128 then [more n,UInt8.ofNat (n / 128)]
  else [more n,more (n / 128),UInt8.ofNat (n / 128 / 128)]

-- Look at most three octets ahead. Matching the shortest spelling below
-- rejects a zero terminal group, a third group above 3 and continuations.
def candidate : Bytes → Option Nat
  | [] => none
  | x::xs =>
    if x.toNat < 128 then some x.toNat else
    match xs with
    | [] => none
    | y::ys =>
      if y.toNat < 128 then some (x.toNat - 128 + 128 * y.toNat) else
      match ys with
      | [] => none
      | z::_ => some (x.toNat - 128 + 128 * (y.toNat - 128 + 128 * z.toNat))

theorem more_nat (n : Nat) : (more n).toNat = 128 + n % 128 :=
  octet (Nat.add_lt_add_left (Nat.mod_lt n (by decide : 0 < 128)) 128)

theorem candidate_leb (n : Nat) (lt : n < 65536) (tail : Bytes) :
    candidate (leb n ++ tail) = some n := by
  have hi : n / 128 / 128 < 256 := by
    apply Nat.lt_of_not_ge
    intro big
    have a := Nat.le_trans (Nat.mul_le_mul_left 128 big) (Nat.mul_div_le (n / 128) 128)
    have b := Nat.le_trans (Nat.mul_le_mul_left 128 a) (Nat.mul_div_le n 128)
    exact Nat.not_le_of_lt lt (Nat.le_trans (by decide) b)
  have cont (k : Nat) : ¬128 + k % 128 < 128 := Nat.not_lt_of_le (Nat.le_add_right ..)
  unfold leb
  split
  next h =>
    simp only [List.cons_append,List.nil_append,candidate,octet (Nat.lt_trans h (by decide)),h,
      ite_true]
  split
  next h =>
    simp only [List.cons_append,List.nil_append,candidate,more_nat,cont,ite_false,
      octet (Nat.lt_trans h (by decide)),h,ite_true,Nat.add_sub_cancel_left,Nat.mod_add_div]
  simp only [List.cons_append,List.nil_append,candidate,more_nat,cont,ite_false,
    octet hi,Nat.add_sub_cancel_left,Nat.mod_add_div]

-- A token represents one literal chunk or one operand, never a row table.
-- The two streams are traversed in lockstep according to the public headers.
inductive Shape where
  | version
  | raw (n : Nat)
  | field (present : Bool)

inductive Token where
  | version
  | raw (bs : Bytes)
  | omitted
  | value (n : Nat)

inductive Fits : Shape → Token → Prop where
  | version : Fits .version .version
  | raw (bs : Bytes) : Fits (.raw bs.length) (.raw bs)
  | omitted : Fits (.field false) .omitted
  | value {n : Nat} : n < 65536 → Fits (.field true) (.value n)

-- None denotes the fixed-stride wire format.
abbrev Format := Option Version

def spell (f : Format) : Token → Bytes
  | .version => match f with | none => [] | some v => [tag v]
  | .raw bs => bs
  | .omitted => match f with | none => [0,0] | some _ => []
  | .value n => match f with | some .D => leb n | _ => [low n,high n]

def number (f : Format) (bs : Bytes) : Option Nat :=
  match f with
  | some .D => candidate bs
  | _ => (take16 bs).map Prod.fst

def read (f : Format) : Shape → Reader Token
  | .version => fun bs => (strip (spell f .version) bs).map fun rest => (.version,rest)
  | .raw n => fun bs =>
    let xs := bs.take n
    if xs.length = n then some (.raw xs,bs.drop n) else none
  | .field false => fun bs => (strip (spell f .omitted) bs).map fun rest => (.omitted,rest)
  | .field true => fun bs => do
    let n ← number f bs
    if n < 65536 then
      let rest ← strip (spell f (.value n)) bs
      some (.value n,rest)
    else none

theorem read_ok {f : Format} {a : Shape} {bs rest : Bytes} {t : Token}
    (h : read f a bs = some (t,rest)) : Fits a t ∧ bs = spell f t ++ rest := by
  cases a with
  | version =>
    obtain ⟨_,e,p⟩ := Option.map_eq_some_iff.mp h
    cases p
    exact ⟨.version,strip_iff.mp e⟩
  | raw n =>
    simp only [read] at h
    split at h
    next len =>
      cases h
      have fit := Fits.raw (bs.take n)
      rw [len] at fit
      exact ⟨fit,(List.take_append_drop n bs).symm⟩
    contradiction
  | field b =>
    cases b
    · obtain ⟨_,e,p⟩ := Option.map_eq_some_iff.mp h
      cases p
      exact ⟨.omitted,strip_iff.mp e⟩
    simp only [read] at h
    obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next lt =>
      obtain ⟨_,e,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨.value lt,strip_iff.mp e⟩
    contradiction

theorem read_spell {a : Shape} {t : Token} (h : Fits a t) (f : Format) (rest : Bytes) :
    read f a (spell f t ++ rest) = some (t,rest) := by
  cases h with
  | version => simp only [read,strip_iff.mpr (rfl : _ = spell f .version ++ rest)]; rfl
  | raw bs => simp [read,spell]
  | omitted => simp only [read,strip_iff.mpr (rfl : _ = spell f .omitted ++ rest)]; rfl
  | @value n lt =>
    have get : number f (spell f (.value n) ++ rest) = some n := by
      have fixed : (take16 ([low n,high n] ++ rest)).map Prod.fst = some n :=
        congrArg some (word_parts lt)
      cases f with
      | none => exact fixed
      | some v => cases v; exact fixed; exact candidate_leb n lt rest
    apply Option.bind_eq_some_iff.mpr
    refine ⟨n,get,?_⟩
    rw [ite_eq_left lt]
    exact Option.bind_eq_some_iff.mpr ⟨rest,strip_iff.mpr rfl,rfl⟩

def width (f : Format) : Token → Nat
  | .version => if f.isSome then 1 else 0
  | .raw bs => bs.length
  | .omitted => if f.isSome then 0 else 2
  | .value n => match f with
    | some .D => if n < 128 then 1 else if n / 128 < 128 then 2 else 3
    | _ => 2

theorem width_ok (f : Format) (t : Token) : width f t = (spell f t).length := by
  cases f with
  | none => cases t <;> rfl
  | some v =>
    cases v <;> cases t <;> try rfl
    simp only [width,spell,leb]
    split; rfl; split <;> rfl

abbrev Streams := Bytes × Bytes
def empty : Streams := ([],[])
def size (x : Streams) := x.1.length + x.2.length
def join (x y : Streams) : Streams := (x.1 ++ y.1,x.2 ++ y.2)
def rev (x : Streams) : Streams := (x.1.reverse,x.2.reverse)
def chunk (proof : Bool) (f : Format) (t : Token) : Streams :=
  if proof then ([],spell f t) else (spell f t,[])

theorem chunk_size (proof : Bool) (f : Format) (t : Token) (x : Streams) :
    size (join (chunk proof f t) x) = width f t + size x := by
  cases proof <;>
    simp [size,join,chunk,width_ok,Nat.add_assoc,Nat.add_left_comm]

def consume (proof : Bool) (f : Format) (a : Shape) (x : Streams) : Option (Token × Streams) :=
  if proof then (read f a x.2).map fun (t,r) => (t,x.1,r)
  else (read f a x.1).map fun (t,r) => (t,r,x.2)

theorem consume_ok {p : Bool} {f : Format} {a : Shape} {x r : Streams} {t : Token}
    (h : consume p f a x = some (t,r)) : Fits a t ∧ x = join (chunk p f t) r := by
  cases p <;> simp only [consume,Bool.false_eq_true,ite_true,ite_false] at h <;>
    obtain ⟨⟨u,tail⟩,e,eq⟩ := Option.map_eq_some_iff.mp h <;> cases eq <;>
    obtain ⟨fit,same⟩ := read_ok e <;> refine ⟨fit,?_⟩ <;> simp [join,chunk,← same]

theorem consume_chunk {a : Shape} {t : Token} (h : Fits a t) (p : Bool) (f : Format)
    (r : Streams) : consume p f a (join (chunk p f t) r) = some (t,r) := by
  cases p <;> simp [consume,join,chunk,read_spell h]

-- Only a small stack of commands is live. A row schedules exactly six
-- positions, including all mandatory zeros in the fixed stream. `left`
-- is the number of further rows, so no expanded table is needed to size it.
inductive Command where
  | version | header | part | deps (e : Nat) | frame | payload (p u g : Nat)
  | row (proof : Bool) (left : Nat)
  | arg (proof present : Bool)
  | bitmap (u g : Nat)
  | copy (n : Nat)

def Command.shape : Command → Shape
  | .version => .version
  | .header | .part => .raw 4
  | .deps e => .raw (2*e)
  | .frame => .raw 8
  | .payload .. => .raw 2
  | .row .. => .raw 1
  | .arg _ present => .field present
  | .bitmap u _ => .raw (mapBytes u)
  | .copy n => .raw (min 256 n)

def Command.detached : Command → Bool
  | .payload .. => true
  | .row proof _ | .arg proof _ => proof
  | _ => false

def rows (proof : Bool) : Nat → List Command → List Command
  | 0,cs => cs
  | n+1,cs => .row proof n :: cs

structure Bill where
  fixed : Nat := 0
  compact : Nat := 0
  frames : Nat := 0
  edges : Nat := 0
  rows : Nat := 0
  ticks : Nat := 0
  deriving DecidableEq

structure Scan where
  todo : List Command := [.version,.header]
  scopes : Scopes := #[]
  bill : Bill := {}

-- Both directions schedule the very same reads. The only consumers of
-- operand values are the positional reader and writer, never the meter.
def schedule (budget : Nat) (s : Scan) (c : Command) (t : Token) : Option Scan :=
  let cs := s.todo.tail
  let b := s.bill
  match c,t with
  | .version,_ | .arg ..,_ => some {s with todo := cs}
  | .header,.raw bs => do
    let (m,_) ← pinHeader bs
    some {s with todo := List.replicate m .part ++ cs}
  | .part,.raw bs => do
    let ((e,n),_) ← partHeader bs
    let frames := b.frames + n
    let edges := b.edges + e
    let ticks := b.ticks + scopeCharge s.scopes.size e
    if frames > frameCap ∨ edges > edgeCap ∨ ticks > budget then none else
      some {s with todo := .deps e :: (List.replicate n .frame ++ cs),
                   bill := {b with frames,edges,ticks}}
  | .deps e,.raw bs => do
    let (ds,_) ← many take16 e bs
    let scope ← newScope s.scopes ds
    some {s with todo := cs, scopes := s.scopes.push scope}
  | .frame,.raw bs => do
    let ((p,u,g),_) ← frameHeader bs
    some {s with todo := .payload p u g :: cs}
  | .payload p u g,.raw bs => do
    let (q,_) ← take16 bs
    let count := b.rows + (p+q)
    let ticks := b.ticks + (publicCharge (s.scopes.size-1) p u g + q)
    if p+q > cap ∨ count > rowCap ∨ ticks > budget then none else
      some {s with todo := rows false p (rows true q (.bitmap u g :: cs)),
                   bill := {b with rows := count,ticks}}
  | .row proof n,.raw [op] => do
    let mask ← positions op.toNat
    let args := (List.range 6).map (fun i => Command.arg proof (digit mask i))
    some {s with todo := args ++ rows proof n cs}
  | .bitmap u g,.raw bs =>
    if padding bs.toArray u then
      let n := 4 * countReuse bs.toArray u 0 0 + 2*g
      some {s with todo := .copy n :: cs}
    else none
  | .copy n,_ => some {s with todo := if n ≤ 256 then cs else .copy (n-256) :: cs}
  | _,_ => none

def advance (v : Version) (budget : Nat) (s : Scan) (c : Command) (t : Token) : Option Scan :=
  (schedule budget s c t).map fun r =>
    {r with bill := {r.bill with fixed := s.bill.fixed + width none t,
                                 compact := s.bill.compact + width (some v) t}}

def Bounded (budget : Nat) (b : Bill) :=
  0 < budget ∧ budget ≤ workCap ∧ b.fixed ≤ byteCap ∧ b.compact ≤ byteCap ∧
  b.frames ≤ frameCap ∧ b.edges ≤ edgeCap ∧ b.rows ≤ rowCap ∧ b.ticks ≤ budget

instance boundedDec (budget : Nat) (b : Bill) : Decidable (Bounded budget b) := by
  unfold Bounded
  infer_instance

-- At least one fixed byte per command except for the tag, empty dependency
-- blocks and the two possibly empty trailing segments of each frame.
def fuel := byteCap + moduleCap + 2 * frameCap + 2

def drive (v : Version) (budget : Nat) (f g : Format) (emit : Bool) :
    Nat → Scan → Streams → Streams → Option (Bill × Streams)
  | 0,_,_,_ => none
  | n+1,s,x,acc =>
    match s.todo with
    | [] =>
      if x = empty ∧ Bounded budget s.bill then some (s.bill,rev acc) else none
    | c::_ => do
      let (t,r) ← consume c.detached f c.shape x
      let next ← advance v budget s c t
      let acc := if emit then join (rev (chunk c.detached g t)) acc else acc
      drive v budget f g emit n next r acc

-- A trace is a proof object only. Its transitions are independent of the
-- direction and of whether output was enabled. This also accounts for
-- zero-width tokens, so a successful read has just one spelling.
inductive Trace (v : Version) (budget : Nat) (f g : Format) :
    Nat → Scan → Streams → Streams → Bill → Prop where
  | done {n s} : s.todo = [] → Bounded budget s.bill →
      Trace v budget f g (n+1) s empty empty s.bill
  | step {n s c cs t next x y b} :
      s.todo = c::cs → Fits c.shape t → advance v budget s c t = some next →
      Trace v budget f g n next x y b →
      Trace v budget f g (n+1) s (join (chunk c.detached f t) x) (join (chunk c.detached g t) y) b

variable {v : Version} {budget n : Nat} {s : Scan} {x y z acc : Streams} {b : Bill}
  {f g : Format} {emit : Bool}

theorem Trace.swap (h : Trace v budget f g n s x y b) : Trace v budget g f n s y x b := by
  induction h with
  | done e bounds => exact .done e bounds
  | step e fit next _ ih => exact .step e fit next ih

theorem Trace.account (h : Trace v budget none (some v) n s x y b) :
    Bounded budget b ∧ b.fixed = s.bill.fixed + size x ∧ b.compact = s.bill.compact + size y := by
  induction h with
  | done _ room => exact ⟨room,rfl,rfl⟩
  | step _ _ next _ ih =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp next
    cases eq
    obtain ⟨room,a,d⟩ := ih
    exact ⟨room,by rw [a,chunk_size,← Nat.add_assoc],
      by rw [d,chunk_size,← Nat.add_assoc]⟩

def result (emit : Bool) (acc y : Streams) :=
  if emit then join (rev acc) y else rev acc

theorem result_empty (emit : Bool) (acc : Streams) : result emit acc empty = rev acc := by
  cases emit <;> simp [result,join,empty]

theorem result_step (emit : Bool) (acc piece y : Streams) :
    result emit (if emit then join (rev piece) acc else acc) y =
    result emit acc (join piece y) := by
  cases emit <;> simp [result,join,rev,List.append_assoc]

theorem drive_ok (h : drive v budget f g emit n s x acc = some (b,z)) :
    ∃ y, Trace v budget f g n s x y b ∧ z = result emit acc y := by
  induction n generalizing s x acc with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at h
    split at h
    next stop =>
      split at h
      next ok =>
        cases h
        rw [ok.1]
        exact ⟨empty,.done stop ok.2,(result_empty ..).symm⟩
      contradiction
    next c cs eq =>
      obtain ⟨⟨t,r⟩,e,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨next,d,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨fit,same⟩ := consume_ok e
      obtain ⟨tail,trace,out⟩ := ih h
      rw [same]
      exact ⟨_,.step eq fit d trace,out.trans (result_step ..)⟩

theorem Trace.execute (h : Trace v budget f g n s x y b) (emit : Bool) (acc : Streams) :
    drive v budget f g emit n s x acc = some (b,result emit acc y) := by
  induction h generalizing acc with
  | done stop room =>
    rw [drive,stop,result_empty]
    exact ite_eq_left ⟨rfl,room⟩
  | @step n s c cs t next x y b eq fit step _ ih =>
    simp only [drive,eq,consume_chunk fit]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨_,rfl,?_⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨_,step,?_⟩
    rw [← result_step]
    exact ih _

-- The first pass has no output accumulator growth. In particular, oversized
-- inputs never require a length traversal beyond the bounded grammar.
def reserve (v : Version) (budget : Nat) (f g : Format) (x : Streams) : Option Bill :=
  if budget = 0 ∨ workCap < budget then none else
    (drive v budget f g false fuel {} x empty).map Prod.fst

def convert (v : Version) (budget : Nat) (f g : Format) (x : Streams) :
    Option (Bill × Streams) := do
  let b ← reserve v budget f g x
  let (actual,y) ← drive v budget f g true fuel {} x empty
  if b = actual then some (b,y) else none

theorem Trace.room (h : Trace v budget f g n s x y b) : Bounded budget b := by
  induction h with
  | done _ room => exact room
  | step _ _ _ _ ih => exact ih

theorem reserve_iff : reserve v budget f g x = some b ↔
    ∃ y, Trace v budget f g fuel {} x y b := by
  constructor
  · intro h
    unfold reserve at h
    split at h
    · contradiction
    obtain ⟨⟨bill,_⟩,e,eq⟩ := Option.map_eq_some_iff.mp h
    change bill = b at eq
    subst bill
    obtain ⟨y,trace,_⟩ := drive_ok e
    exact ⟨y,trace⟩
  rintro ⟨y,h⟩
  have room := h.room
  have ok : ¬(budget = 0 ∨ workCap < budget) :=
    fun e => e.elim (Nat.ne_of_gt room.1) (Nat.not_lt_of_le room.2.1)
  rw [reserve,ite_eq_right ok,h.execute]
  rfl

theorem convert_iff : convert v budget f g x = some (b,y) ↔
    Trace v budget f g fuel {} x y b := by
  constructor
  · intro h
    obtain ⟨bill,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨actual,z⟩,run,h⟩ := Option.bind_eq_some_iff.mp h
    change (if bill = actual then some (bill,z) else none) = some (b,y) at h
    split at h
    next eq =>
      cases h
      subst actual
      obtain ⟨_,trace,rfl⟩ := drive_ok run
      exact trace
    contradiction
  intro h
  have dry := (reserve_iff (f := f) (g := g)).mpr ⟨y,h⟩
  exact Option.bind_eq_some_iff.mpr ⟨b,dry,Option.bind_eq_some_iff.mpr
    ⟨_,h.execute true empty,ite_eq_left rfl⟩⟩

-- Cross-check the receipt against the unmodified fixed wire meter. Neither
-- a semantic verdict nor a choice of consumer pin comes from this test.
def agrees (budget : Nat) (x : Streams) (b : Bill) : Bool :=
  match preflight budget x.1 x.2 with
  | none => false
  | some m => decide (b.frames = m.frames ∧ b.edges = m.edges ∧
      b.rows = m.rows ∧ b.ticks = m.ticks)

def Eligible (v : Version) (budget : Nat) (x : Streams) :=
  ∃ b, reserve v budget none (some v) x = some b ∧ agrees budget x b = true

def pack (v : Version) (budget : Nat) (x : Streams) : Option Streams := do
  let (b,y) ← convert v budget none (some v) x
  if agrees budget x b then some y else none

def expand (v : Version) (budget : Nat) (y : Streams) : Option Streams := do
  let (b,x) ← convert v budget (some v) none y
  if agrees budget x b then some x else none

theorem pack_iff : pack v budget x = some y ↔
    ∃ b, Trace v budget none (some v) fuel {} x y b ∧ agrees budget x b = true := by
  constructor
  · intro h
    obtain ⟨⟨b,z⟩,run,h⟩ := Option.bind_eq_some_iff.mp h
    change (if agrees budget x b then some z else none) = some y at h
    split at h
    next ok => cases h; exact ⟨b,convert_iff.mp run,ok⟩
    contradiction
  rintro ⟨b,trace,ok⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,convert_iff.mpr trace,ite_eq_left ok⟩

theorem expand_iff : expand v budget y = some x ↔ pack v budget x = some y := by
  rw [pack_iff]
  constructor
  · intro h
    obtain ⟨⟨b,z⟩,run,h⟩ := Option.bind_eq_some_iff.mp h
    change (if agrees budget z b then some z else none) = some x at h
    split at h
    next ok => cases h; exact ⟨b,(convert_iff.mp run).swap,ok⟩
    contradiction
  rintro ⟨b,trace,ok⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,convert_iff.mpr trace.swap,ite_eq_left ok⟩

theorem expand_pack (h : Eligible v budget x) :
    (pack v budget x).bind (expand v budget) = some x := by
  obtain ⟨b,dry,ok⟩ := h
  obtain ⟨y,trace⟩ := reserve_iff.mp dry
  have packed := pack_iff.mpr ⟨b,trace,ok⟩
  exact Option.bind_eq_some_iff.mpr ⟨y,packed,expand_iff.mpr packed⟩

theorem pack_expand (h : expand v budget y = some x) : pack v budget x = some y :=
  expand_iff.mp h

-- Reservation precedes emission, including when a later frame is unused.
-- A successful scan fixes both byte lengths and all four proof graph counters.
theorem reserve_bounded (h : reserve v budget (some v) none y = some b) :
    Bounded budget b ∧ b.compact = size y ∧
    ∃ x, b.fixed = size x ∧ drive v budget (some v) none true fuel {} y empty = some (b,x) := by
  obtain ⟨x,trace⟩ := reserve_iff.mp h
  obtain ⟨room,fixed,compact⟩ := trace.swap.account
  exact ⟨room,compact.trans (Nat.zero_add _),x,fixed.trans (Nat.zero_add _),trace.execute true empty⟩

theorem expand_reserved (h : expand v budget y = some x) :
    ∃ b m, reserve v budget (some v) none y = some b ∧ Bounded budget b ∧
      b.fixed = size x ∧ b.compact = size y ∧ preflight budget x.1 x.2 = some m ∧
      b.frames = m.frames ∧ b.edges = m.edges ∧ b.rows = m.rows ∧ b.ticks = m.ticks := by
  obtain ⟨b,trace,ok⟩ := pack_iff.mp (expand_iff.mp h)
  obtain ⟨room,fixed,compact⟩ := trace.account
  unfold agrees at ok
  split at ok
  · contradiction
  next m e =>
    exact ⟨b,m,reserve_iff.mpr ⟨x,trace.swap⟩,room,fixed.trans (Nat.zero_add _),
      compact.trans (Nat.zero_add _),e,of_decide_eq_true ok⟩

def checkCompact (v : Version) (budget : Nat) (pin : Bytes) (y : Streams) : Option Evidence := do
  let x ← expand v budget y
  if pin = x.1 then checkGraph budget pin x.2 else none

theorem checked {pin : Bytes} {e : Evidence} (h : checkCompact v budget pin y = some e) :
    ∃ b proof, reserve v budget (some v) none y = some b ∧ Bounded budget b ∧
      expand v budget y = some (pin,proof) ∧ checkGraph budget pin proof = some e ∧
      b.ticks = price e.plan.parts e.proofs ∧ b.ticks = e.state.batch.ticks := by
  obtain ⟨⟨p,q⟩,expanded,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next same =>
    change pin = p at same
    subst p
    obtain ⟨b,m,dry,room,_,_,charge,_,_,_,ticks⟩ := expand_reserved expanded
    have d := graph_decode h
    obtain ⟨m',run,cost,_⟩ := d.reserved
    have eq := Option.some.inj (charge.symm.trans run)
    subst m'
    have paid := ticks.trans cost
    exact ⟨b,q,dry,room,expanded,h,paid,paid.trans (checkPlan_sound d.accepted).reserved.symm⟩
  contradiction

end OathKernel.Codec
