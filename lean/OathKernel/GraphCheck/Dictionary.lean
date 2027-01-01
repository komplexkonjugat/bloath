import OathKernel.Accounting
import OathKernel.Position

/- Only public descriptors enter the common dictionary. A number on the wire
   either names an earlier cell or allocates exactly the next cell. The local
   addresses themselves are never rewritten before checking a proof. -/
namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 850000

abbrev Names := Array Nat

/- A frame starts at the preceding frame's next free ID. Its entire bitmap
   precedes its explicit IDs. Bit i (low bit first) is one for reuse. -/
def wide (a b c d : UInt8) := word a b + 65536 * word c d
def mapBytes (u : Nat) := (u+7)/8
def reuse (tags : Array UInt8) (i : Nat) :=
  digit (tags[i/8]?.getD 0).toNat (i%8)

abbrev padding (tags : Array UInt8) (u : Nat) :=
  u%8 = 0 ∨ (tags[u/8]?.getD 0).toNat < 2^(u%8)

structure MapCursor where
  ids : Names
  next : Nat
  rest : Bytes

def readIDs (tags : Array UInt8) : Nat → MapCursor → Option MapCursor
  | 0,s => some s
  | n+1,s =>
    if reuse tags s.ids.size then
      match s.rest with
      | a::b::c::d::bs =>
        let j := wide a b c d
        if j < s.next then readIDs tags n ⟨s.ids.push j,s.next,bs⟩ else none
      | _ => none
    else readIDs tags n ⟨s.ids.push s.next,s.next+1,s.rest⟩

def readMap (base u : Nat) (bs : Bytes) : Option MapCursor :=
  let tags := (bs.take (mapBytes u)).toArray
  if tags.size = mapBytes u ∧ padding tags u then
    readIDs tags u ⟨#[],base,bs.drop (mapBytes u)⟩
  else none

-- A specification of the actual bytes consumed, including the strict
-- earlier-ID requirement even for references to cells in this same frame.
inductive Assignment (tags : Array UInt8) : Nat → MapCursor → MapCursor → Prop where
  | done {s} : Assignment tags 0 s s
  | fresh {n s t} : reuse tags s.ids.size = false →
      Assignment tags n ⟨s.ids.push s.next,s.next+1,s.rest⟩ t → Assignment tags (n+1) s t
  | old {n s t a b c d bs} : reuse tags s.ids.size = true → s.rest = a::b::c::d::bs →
      wide a b c d < s.next →
      Assignment tags n ⟨s.ids.push (wide a b c d),s.next,bs⟩ t → Assignment tags (n+1) s t

def reused (tags : Array UInt8) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,i => (reuse tags i).toNat + reused tags n (i+1)

theorem readIDs_ok {tags : Array UInt8} {n : Nat} {s t : MapCursor}
    (h : readIDs tags n s = some t) : Assignment tags n s t ∧
    t.ids.size = s.ids.size + n ∧ t.next + reused tags n s.ids.size = s.next + n ∧
    s.rest.length = 4 * reused tags n s.ids.size + t.rest.length := by
  induction n generalizing s with
  | zero =>
    cases h
    exact ⟨.done,rfl,rfl,(Nat.zero_add _).symm⟩
  | succ n ih =>
    rw [readIDs] at h
    split at h
    next bit =>
      split at h
      next a b c d bs eq =>
        dsimp only at h
        split at h
        next lt =>
          obtain ⟨run,size,count,len⟩ := ih h
          simp only [Array.size_push] at size count len
          refine ⟨.old bit eq lt run,?_,?_,?_⟩
          · rw [size,Nat.succ_add]; rfl
          · rw [reused,bit,Bool.toNat_true,Nat.add_comm 1,← Nat.add_assoc,count]; rfl
          rw [eq,reused,bit,Bool.toNat_true,Nat.mul_add,Nat.mul_one,Nat.add_assoc,← len,
            Nat.add_comm 4]; rfl
        contradiction
      contradiction
    next bit =>
      have zero := Bool.eq_false_iff.mpr bit
      obtain ⟨run,size,count,len⟩ := ih h
      simp only [Array.size_push] at size count len
      refine ⟨.fresh zero run,?_,?_,?_⟩
      · rw [size,Nat.succ_add]; rfl
      · rw [reused,zero,Bool.toNat_false,Nat.zero_add,count,Nat.succ_add]; rfl
      rw [reused,zero,Bool.toNat_false,Nat.zero_add,len]

theorem readMap_ok {base u : Nat} {bs : Bytes} {t : MapCursor}
    (h : readMap base u bs = some t) :
    ∃ tags tail, bs = tags ++ tail ∧ tags.length = mapBytes u ∧ padding tags.toArray u ∧
      Assignment tags.toArray u ⟨#[],base,tail⟩ t ∧ t.ids.size = u ∧
      t.next + reused tags.toArray u 0 = base + u ∧
      bs.length = mapBytes u + 4 * reused tags.toArray u 0 + t.rest.length := by
  unfold readMap at h
  dsimp only at h
  split at h
  next ok =>
    obtain ⟨run,size,count,len⟩ := readIDs_ok h
    have width := ok.1
    rw [List.size_toArray] at width
    refine ⟨_,_,(List.take_append_drop _ _).symm,width,ok.2,
      run,size.trans (Nat.zero_add _),count,?_⟩
    have eq := congrArg List.length (List.take_append_drop (mapBytes u) bs)
    rw [List.length_append,width,len,← Nat.add_assoc] at eq
    exact eq.symm
  contradiction

-- The header pass traverses the same bits without allocating the ID vector.
def skipBytes : Nat → Bytes → Option Bytes
  | 0,bs => some bs
  | _+1,[] => none
  | n+1,_::bs => skipBytes n bs

def countReuse (tags : Array UInt8) : Nat → Nat → Nat → Nat
  | 0,_,r => r
  | n+1,i,r => countReuse tags n (i+1) (r + (reuse tags i).toNat)

theorem countReuse_eq (tags : Array UInt8) (n i r : Nat) :
    countReuse tags n i r = r + reused tags n i := by
  induction n generalizing i r with
  | zero => rfl
  | succ n ih => rw [countReuse,ih,Nat.add_assoc,reused]

def skipMap (u : Nat) (bs : Bytes) : Option Bytes :=
  let tags := (bs.take (mapBytes u)).toArray
  if tags.size = mapBytes u ∧ padding tags u then
    skipBytes (4 * countReuse tags u 0 0) (bs.drop (mapBytes u))
  else none

theorem Assignment.skip {tags : Array UInt8} {n : Nat} {s t : MapCursor}
    (h : Assignment tags n s t) :
    skipBytes (4 * reused tags n s.ids.size) s.rest = some t.rest := by
  induction h with
  | done => rfl
  | fresh bit _ ih =>
    simp only [Array.size_push] at ih
    rw [reused,bit,Bool.toNat_false,Nat.zero_add]
    exact ih
  | old bit eq _ _ ih =>
    simp only [Array.size_push] at ih
    rw [reused,bit,Bool.toNat_true,Nat.mul_add,Nat.mul_one,Nat.add_comm 4,eq]
    exact ih

theorem skipMap_agrees {base u : Nat} {bs : Bytes} {t : MapCursor}
    (h : readMap base u bs = some t) : skipMap u bs = some t.rest := by
  unfold readMap at h
  dsimp only at h
  split at h
  next ok =>
    unfold skipMap
    dsimp only
    rw [ite_eq_left ok,countReuse_eq,Nat.zero_add]
    exact (readIDs_ok h).1.skip
  contradiction

def ref (f : Names) (i : Nat) := f[i]?.getD 0

-- Provider k is global to the entire consumer package. Only syntax
-- addresses are translated. Variable numbers and predicate slots are local.
def describe (f : Names) : Head → Head
  | .fork x y => .fork (ref f x) (ref f y)
  | .left x => .left (ref f x)
  | .right x => .right (ref f x)
  | .sel x y z => .sel (ref f x) (ref f y) (ref f z)
  | .fold x z s i => .fold (ref f x) (ref f z) (ref f s) i
  | .eq x y => .eq (ref f x) (ref f y)
  | .conj p q => .conj (ref f p) (ref f q)
  | .disj p q => .disj (ref f p) (ref f q)
  | .imp p q => .imp (ref f p) (ref f q)
  | .all p i => .all (ref f p) i
  | .ex p i => .ex (ref f p) i
  | .atom x k => .atom (ref f x) k
  | .probe x k => .probe (ref f x) k
  | .hide p k => .hide (ref f p) k
  | h => h

structure At (f : Names) (t d : Table) (i : Nat) : Prop where
  bound : ref f i < d.size
  shape : hd d (ref f i) = describe f (hd t i)
  vars : fv d (ref f i) = fv t i
  rels : fr d (ref f i) = fr t i

structure Embeds (f : Names) (t d : Table) : Prop where
  complete : f.size = t.size
  cell : ∀ i, i < t.size → At f t d i

def entry (f : Names) (t d : Table) (i : Nat) : Option Table :=
  let j := ref f i
  let h := describe f (hd t i)
  if j = d.size then
    if arity d h ∧ mask d h = fv t i ∧ relMask d h = fr t i then some (add d h) else none
  else if j < d.size ∧ hd d j = h ∧ fv d j = fv t i ∧ fr d j = fr t i then some d
  else none

def entries (f : Names) (t : Table) : Nat → Table → Option Table
  | 0,d => some d
  | n+1,d => (entries f t n d).bind fun u => entry f t u n

def extend (f : Names) (t d : Table) :=
  if f.size = t.size then entries f t t.size d else none

def Prefix (d e : Table) := d.size ≤ e.size ∧ ∀ i, i < d.size → peek e i = peek d i
def Dictionary (d : Table) := Fits d ∧ ∀ η, ∃ v, Model η d v

variable {d u v t : Table} {f : Names} {h : Head} {i j n : Nat}
  {η : Relations} {a b : Den}

theorem Prefix.refl (d : Table) : Prefix d d := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem Prefix.trans (x : Prefix d u) (y : Prefix u v) : Prefix d v :=
  ⟨Nat.le_trans x.1 y.1,fun i l => (y.2 i (Nat.lt_of_lt_of_le l x.1)).trans (x.2 i l)⟩

theorem At.later (c : At f t d i) (x : Prefix d u) : At f t u i :=
  ⟨Nat.lt_of_lt_of_le c.bound x.1,by rw [hd,x.2 _ c.bound]; exact c.shape,
    by rw [fv,x.2 _ c.bound]; exact c.vars,by rw [fr,x.2 _ c.bound]; exact c.rels⟩

theorem Embeds.later (p : Embeds f t d) (x : Prefix d u) : Embeds f t u :=
  ⟨p.complete,fun _ l => (p.cell _ l).later x⟩

theorem empty_dictionary : Dictionary #[] := ⟨fits_empty,fun η => ⟨_,empty_model η⟩⟩

theorem entry_checked (ok : Dictionary d) (e : entry f t d i = some u) :
    Dictionary u ∧ Prefix d u ∧ At f t u i ∧ u.size ≤ d.size+1 := by
  unfold entry at e
  dsimp only at e
  split at e
  next eq =>
    split at e
    next valid =>
      cases e
      refine ⟨⟨fits_add ok.1 _,fun η => ?_⟩,⟨by rw [add,Array.size_push]; exact Nat.le_succ _,?_⟩,?_,
        by rw [add,Array.size_push]; exact Nat.le_refl _⟩
      · obtain ⟨m,h⟩ := ok.2 η
        exact ⟨_,h.grow valid.1⟩
      · exact fun _ lt => old_peek (Nat.ne_of_lt lt)
      refine ⟨by rw [eq,add,Array.size_push]; exact Nat.lt_succ_self _,?_,?_,?_⟩
      · rw [eq,hd,new_peek]
      · rw [eq,fv,new_peek]; exact valid.2.1
      rw [eq,fr,new_peek]; exact valid.2.2
    contradiction
  split at e
  next h =>
    cases e
    exact ⟨ok,.refl _,⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,Nat.le_succ _⟩
  contradiction

theorem entries_checked (ok : Dictionary d) (e : entries f t n d = some u) :
    Dictionary u ∧ Prefix d u ∧ (∀ i, i < n → At f t u i) ∧ u.size ≤ d.size+n := by
  induction n generalizing u with
  | zero =>
    cases e
    exact ⟨ok,.refl _,fun i l => False.elim (Nat.not_lt_zero i l),Nat.le_refl _⟩
  | succ n ih =>
    rw [entries] at e
    obtain ⟨x,a,b⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨good,first,old,len⟩ := ih a
    obtain ⟨next,last,here,small⟩ := entry_checked good b
    refine ⟨next,first.trans last,?_,Nat.le_trans small (Nat.succ_le_succ len)⟩
    intro j lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · exact (old _ l).later last
    exact here

theorem extend_checked (ok : Dictionary d) (e : extend f t d = some u) :
    Dictionary u ∧ Prefix d u ∧ Embeds f t u ∧ u.size ≤ d.size+t.size := by
  unfold extend at e
  split at e
  next same =>
    obtain ⟨a,b,c,h⟩ := entries_checked ok e
    exact ⟨a,b,⟨same,c⟩,h⟩
  contradiction

theorem descriptor_meaning (f : Names) (p : before n h)
    (agree : ∀ i, i < n → b (ref f i) = a i) :
    meaning η b (describe f h) = meaning η a h := by
  funext ρ
  cases h <;> simp only [describe,meaning,before] at *
  case left | right | atom | probe | hide | all | ex => rw [agree _ p]
  case fork | eq | conj | disj | imp => rw [agree _ p.1,agree _ p.2]
  case sel | fold => rw [agree _ p.1,agree _ p.2.1,agree _ p.2.2]

theorem Embeds.read (m : Embeds f t d) (src : Model η t a) (dst : Model η d b)
    (lt : i < t.size) : b (ref f i) = a i := by
  suffices ∀ n j, j < n → j < t.size → b (ref f j) = a j from this _ _ lt lt
  intro n
  induction n with
  | zero => intro j h; exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro j k l
    rw [dst.eval,(m.cell _ l).shape,src.eval]
    exact descriptor_meaning _ (src.ordered j)
      (fun r h => ih _ (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ k)) (Nat.lt_trans h l))

theorem Embeds.sort (m : Embeds f t d) (l : i < t.size) :
    value d (ref f i) = value t i ∧ formula d (ref f i) = formula t i := by
  rw [value,formula,(m.cell _ l).shape,value,formula]
  cases hd t i <;> exact ⟨rfl,rfl⟩

end OathKernel.GraphCheck
