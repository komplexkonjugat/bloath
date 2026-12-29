import Oath.Wasm.Wrappers.Cold

/- The exported parameters are raw i64 words, followed by one length
   per view. A raw invocation need not be representable as source data.
   In particular the rejection theorem does not require the host to
   have allocated the claimed extent. -/
namespace Oath.Wasm.Structural.Wrappers
open Linear
open BIR.Opt.Release (Arg Param accepts)
open BIR.Generic (Values sliceWord)
set_option backward.match.sparseCases false

abbrev EntrySpec := BIR.Opt.Release.Export
abbrev Field := Nat × Param

def fitsField (d : Linear.Plan) (l : Layout) (p : Field) :=
  p.1 < l.arity && match p.2 with
  | .word w => width w && decide (d.kind l (.slot p.1) = .scalar)
  | .view size => size.all (· < 2^64) &&
      decide (d.kind l (.slot p.1) = .view size ∧ d.views.idxOf p.1 < d.views.length)

def consistent (d : Linear.Plan) (l : Layout) (e : EntrySpec) :=
  decide (l.id = e.id ∧ e.params.map Prod.fst = List.range l.arity) &&
    e.params.all (fitsField d l) &&
    d.views.all fun i => e.params.any fun p => p.1 == i && (p.2 matches .view _)

def atWord (ns : List Nat) (i : Nat) := (lookup ns i).getD 0

def acceptsRaw (s : Space) (d : Linear.Plan) (l : Layout) (ns : List Nat) (p : Field) :=
  let a := atWord ns p.1
  match p.2 with
  | .word w => decide (a < 2^w)
  | .view size =>
    let n := atWord ns (d.lengthSlot l p.1)
    mapped s a n && size.all (· == n)

def acceptsAll (g : Image) (l : Layout) (e : EntrySpec) (ns : List Nat) :=
  e.params.all (acceptsRaw g.space (g.plan l) l ns)

def test (s : Space) (d : Linear.Plan) (l : Layout) (p : Field) : Seq :=
  match p.2 with
  | .word w =>
    if w < 64 then [(.localGet p.1,[]),(i64 (2^w),[.i64]),(.numeric 0x5a,[.i64,.i64])]
    else [(.int32 0,[])]
  | .view size =>
    Linear.expression (pair p.1 (d.lengthSlot l p.1)) (descriptor s size) [] ++ [(.numeric 0xa7,[.i64])]

def Arity (d : Linear.Plan) (l : Layout) (ns : List Nat) :=
  ns.length = (d.physical l).arity ∧ ∀ n ∈ ns, n < 2^64

def bindings (e : EntrySpec) (args : List Arg) : Values
  | .reg _ => none
  | .slot i => (((e.params.map Prod.fst).zip args).lookup i).map Arg.datum

-- This relation describes where a value was passed. Scalar widths,
-- extent, mapping and the fixed array length are checked by the code.
def Located (d : Linear.Plan) (l : Layout) (mem : Memory) (ns : List Nat) (p : Field) (a : Arg) :=
  match p.2,a with
  | .word _,.word n => lookup ns p.1 = some n
  | .view _,.view base xs =>
    lookup ns p.1 = some base ∧ lookup ns (d.lengthSlot l p.1) = some xs.length ∧
      Cells mem base .full xs.length (sliceWord xs)
  | _,_ => False

structure Packed (g : Image) (l : Layout) (e : EntrySpec) (mem : Memory) (ns : List Nat)
    (args : List Arg) : Prop where
  arity : Arity (g.plan l) l ns
  count : args.length = e.params.length
  fields : ∀ p a, (p,a) ∈ e.params.zip args → Located (g.plan l) l mem ns p a

variable {d : Linear.Plan} {l : Layout} {s : Space} {ns : List Nat} {e : EntrySpec}
  {p : Field} {a : Arg} {g : Image} {mem : Memory} {args : List Arg}
  {c : Site} {ls : Locals} {r : Ram} {i : Nat}

theorem parameter_read (rawArgs : Arity d l ns)
    (live : Readable (d.physical l) (input ns) c ls) (lt : i < (d.physical l).arity) :
    Has c ls i (atWord ns i) ∧ atWord ns i < 2^64 := by
  obtain ⟨n,h⟩ := lookup_exists (ns := ns) (rawArgs.1.symm ▸ lt)
  obtain ⟨small,_,get⟩ := live.get (x := .slot i) (by rw [input,h]; rfl : input ns (.slot i) = some (.word n))
  rw [atWord,h]; exact ⟨get,small⟩

theorem test_result (rawArgs : Arity d l ns)
    (live : Readable (d.physical l) (input ns) c ls)
    (floor : s.floor < 2^64) (ok : fitsField d l p) :
    Flow c r ls [] (test s d l p) r ls [flag (if acceptsRaw s d l ns p then 0 else 1)] := by
  obtain ⟨i,t⟩ := p
  obtain ⟨lt,kind⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨get,small⟩ := parameter_read rawArgs live
    (i := i) (Nat.lt_of_lt_of_le (of_decide_eq_true lt) (Nat.le_add_right ..))
  cases t with
  | word w =>
    simp only [test,acceptsRaw,decide_eq_true_eq]
    split
    · next bound =>
      have cap : 2^w < 2^64 := narrow_limit (t := ⟨w,false⟩) bound
      refine ((Flow.get get.1 get.2).seq (.lit cap)).seq (.two (ty := .i32) rfl ?_)
      rw [raw_bits small,raw_bits cap]
      change Calculation.exact (decide (atWord ns i ≥ 2^w)).toNat = _
      split
      · next h => rw [decide_eq_false (Nat.not_le_of_lt h)]; rfl
      · next h => rw [decide_eq_true (Nat.le_of_not_lt h)]; rfl
    · next bound =>
      rw [ite_eq_left (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_not_lt bound)))]
      exact Flow.const32 (by decide)
  | view size =>
    obtain ⟨known,kind⟩ := Bool.and_eq_true_iff.mp kind
    have ix := (of_decide_eq_true kind).2
    obtain ⟨read,n⟩ := parameter_read rawArgs live (i := d.lengthSlot l i) (Nat.add_lt_add_left ix _)
    have values : Reads (pair i (d.lengthSlot l i))
        (inputs (atWord ns i) (atWord ns (d.lengthSlot l i))) c ls := by
      intro x z eq
      change some (BIR.Generic.Datum.word (pair _ _ x)) = some (.word z) at eq
      cases eq; unfold pair; split <;> first | exact get | exact read
    have eval := descriptor_result small n floor (size := size) known
    have path := Flow.test (r := r) values _ eval.eq
    rw [raw_bits eval.lt] at path
    exact path

def placedAt (s : Space) : Arg → Prop
  | .word _ => True
  | .view base xs => mapped s base xs.length = true

theorem Located.accepted (whereAt : Located d l mem ns p a) :
    acceptsRaw s d l ns p = true ↔ accepts .web p.2 a ∧ placedAt s a := by
  obtain ⟨j,ty⟩ := p
  cases ty <;> cases a <;> try contradiction
  · next w x =>
    change lookup ns j = some x at whereAt
    change decide ((lookup ns j).getD 0 < 2^w) = true ↔ decide (x < 2^w) = true ∧ True
    rw [whereAt,and_true]; rfl
  · next size base xs =>
    obtain ⟨addr,len,data⟩ := whereAt
    have words : xs.all (· < 2^32) = true := by
      have tab : (List.range xs.length).map (sliceWord xs) = xs := by
        clear addr len data
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
          exact congrArg (List.cons x) ih
      apply List.all_eq_true.mpr
      intro n h
      rw [← tab] at h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact decide_eq_true (data k (List.mem_range.mp hk)).2
    change _ ↔ (BIR.Opt.Release.Platform.web.extent base xs.length && size.all (· == xs.length) &&
      xs.all (· < 2^32)) = true ∧ _
    simp only [acceptsRaw,atWord,addr,len,Option.getD_some,words,Bool.and_true,Bool.and_eq_true_iff]
    exact ⟨fun h => ⟨⟨(Bool.and_eq_true_iff.mp h.1).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

def Mapped (s : Space) (args : List Arg) := ∀ a ∈ args, placedAt s a

theorem Packed.domain (rep : Packed g l e mem ns args) :
    acceptsAll g l e ns = true ↔ e.valid .web args ∧ Mapped g.space args := by
  have fst := List.map_fst_zip (Nat.le_of_eq rep.count.symm)
  have snd := List.map_snd_zip (Nat.le_of_eq rep.count)
  constructor
  · intro pass
    have pieces (p a) (h : (p,a) ∈ e.params.zip args) :=
      (Located.accepted (s := g.space) (rep.fields p a h)).mp (List.all_eq_true.mp pass _ (List.of_mem_zip h).1)
    refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rep.count,List.all_eq_true.mpr ?_⟩,?_⟩
    · rintro ⟨p,a⟩ h; exact (pieces p a h).1
    · intro a h
      rw [← snd] at h
      obtain ⟨⟨p,_⟩,ha,rfl⟩ := List.mem_map.mp h
      exact (pieces _ _ ha).2
  · rintro ⟨ok,placed⟩
    apply List.all_eq_true.mpr
    intro p h
    rw [← fst] at h
    obtain ⟨⟨_,a⟩,ha,rfl⟩ := List.mem_map.mp h
    exact (Located.accepted (rep.fields _ _ ha)).mpr
      ⟨List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ ha,placed _ (List.of_mem_zip ha).2⟩

theorem Packed.arguments (rep : Packed g l e mem ns args) (sig : consistent (g.plan l) l e)
    (pass : acceptsAll g l e ns) :
    Arguments g.space (g.plan l) l mem ns (bindings e args) := by
  obtain ⟨both,views⟩ := Bool.and_eq_true_iff.mp sig
  have typed := (Bool.and_eq_true_iff.mp both).2
  have facts (p a) (h : (p,a) ∈ e.params.zip args) :=
    And.intro (rep.fields p a h) (And.intro (List.all_eq_true.mp typed _ (List.of_mem_zip h).1)
      (List.all_eq_true.mp pass _ (List.of_mem_zip h).1))
  refine ⟨rep.arity.1,rep.arity.2,fun _ => rfl,?_,?_⟩
  · intro j v hit
    obtain ⟨a,find,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp find
    have present : (j,a) ∈ (e.params.map Prod.fst).zip args := by rw [eq]; exact List.mem_append_right _ (.head _)
    rw [List.zip_map_left] at present
    obtain ⟨⟨⟨_,p⟩,arg⟩,h,eq⟩ := List.mem_map.mp present
    cases eq
    obtain ⟨loc,ok,test⟩ := facts _ _ h
    obtain ⟨lt,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨of_decide_eq_true lt,?_⟩
    cases p <;> cases arg <;> try contradiction
    · rw [of_decide_eq_true (Bool.and_eq_true_iff.mp rest).2]; exact .word loc
    · obtain ⟨ty,ix⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp rest).2
      obtain ⟨addr,len,data⟩ := loc
      simp only [acceptsRaw,atWord,addr,len,Option.getD_some,Bool.and_eq_true_iff] at test
      rw [ty]; exact .view addr len ix test.1 test.2 data
  · intro j h
    obtain ⟨⟨k,p⟩,mem,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp views _ h)
    obtain ⟨eq,view⟩ := Bool.and_eq_true_iff.mp ok
    cases Nat.eq_of_beq_eq_true eq
    cases p <;> try contradiction
    rw [← List.map_fst_zip (Nat.le_of_eq rep.count.symm)] at mem
    obtain ⟨⟨_,a⟩,h,eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨loc,ok,test⟩ := facts _ _ h
    cases a <;> try contradiction
    obtain ⟨addr,len,_⟩ := loc
    obtain ⟨lt,rest⟩ := Bool.and_eq_true_iff.mp ok
    have ty := (of_decide_eq_true (Bool.and_eq_true_iff.mp rest).2).1
    simp only [acceptsRaw,atWord,addr,len,Option.getD_some,Bool.and_eq_true_iff] at test
    exact ⟨of_decide_eq_true lt,_,_,test.1,by rw [Linear.fixed,ty]; exact test.2,addr,len⟩

end Oath.Wasm.Structural.Wrappers
