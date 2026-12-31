import Oath.X64.StorageDomain

/- A cut relates every live source location to its current home, including
   the suspended callers. A move retires only the source binding. -/
namespace Oath.X64.Structural.Storage
open Oath.BIR.Opt.Release (Arg)
open Oath.BIR.Generic (Config Datum Values Site)
set_option backward.match.sparseCases false

def present (m : ByteMap) (sp : Nat) (c : Chunk) :=
  decide (m.load (sp+c.off) c.bytes = some c.value)

def viewAt (m : ByteMap) (sp : Nat) (p : Place) (args : List Arg) (xs : List Nat) :=
  (m.load (sp+p.off) 8).any fun a =>
    decide (m.load (sp+(p.off+8)) 8 = some xs.length) && backing m a xs &&
    args.any fun
      | .view base ys => a == base && decide (xs = ys)
      | _ => false

def represents (ts : Table) (args : List Arg) (m : ByteMap) (sp : Nat) (p : Place) (v : Datum) :=
  match p.fmt,v with
  | .view size,.slice 32 xs => size.all (· == xs.length) && viewAt m sp p args xs
  | _,_ => (chunks ts (ts.length+1) p v).any fun (cs : List Chunk) => cs.all (present m sp)

theorem live_view (h : represents ts args m sp p (.slice 32 xs) = true)
    (fmt : p.fmt = .view size) :
    ∃ a, m.load (sp+p.off) 8 = some a ∧ m.load (sp+(p.off+8)) 8 = some xs.length ∧
      Arg.view a xs ∈ args ∧ ∀ i, i < xs.length → m.load (a+i*4) 4 = some (BIR.Generic.sliceWord xs i) := by
  unfold represents at h
  rw [fmt] at h
  obtain ⟨_,atView⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,addr,hit⟩ := (Option.any_eq_true _ _).mp atView
  obtain ⟨pair,found⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨count,words⟩ := Bool.and_eq_true_iff.mp pair
  refine ⟨a,addr,of_decide_eq_true count,?_,fun _ lt =>
    of_decide_eq_true (List.all_eq_true.mp words _ (List.mem_range.mpr lt))⟩
  obtain ⟨arg,mem,eq⟩ := List.any_eq_true.mp found
  cases arg with
  | word => contradiction
  | view base ys =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp eq
    rw [Nat.eq_of_beq_eq_true left,of_decide_eq_true right]
    exact mem

theorem live_owned (h : represents ts args m sp p (.owned w n a) = true)
    (fmt : p.fmt = .owned w n) (lt : i < n) :
    m.load (sp+(p.off+i*stride w)) (stride w) = some (a i) := by
  unfold represents at h
  rw [fmt] at h
  obtain ⟨_,values,hit⟩ := (Option.any_eq_true _ _).mp h
  simp only [chunks,fmt] at values
  change (do guard (w = w ∧ n = n)
             return (List.range n).map fun i => Chunk.mk (p.off+i*stride w) (stride w) (a i) :
             Option (List Chunk)) = _ at values
  simp only [guard] at values
  cases values
  rw [List.all_map] at hit
  exact of_decide_eq_true (List.all_eq_true.mp hit _ (List.mem_range.mpr lt))

theorem owned_access {s : State} (live : represents ts args s.mem sp p (.owned w n a) = true)
    (fmt : p.fmt = .owned w n) (valid : scalar w = true) (small : p.off < 2^31)
    (ptr : s.gp GP.rsp = .ok sp) (ix : s.gp GP.rcx = .ok i) (lt : i < n) :
    let addr := sp+(p.off+i*stride w)
    addr+stride w ≤ sp+p.endAt ∧
    (∀ store, s.address (access store (stride w) 4 1 p.off).address = .ok addr) ∧
    s.mem.load addr (stride w) = some (a i) := by
  have hit := live_owned live fmt lt
  have pos : 0 < stride w := Nat.le_max_left 1 _
  have limit := (ByteMap.load_allowed hit pos).1
  refine ⟨?_,fun store => effective (s := s) (base := 4) valid store small ptr ix
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) limit),hit⟩
  simp only [Place.endAt,fmt,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (element_fits lt w) _) _

theorem view_access {s : State} (live : represents ts args s.mem sp p (.slice 32 xs) = true)
    (fmt : p.fmt = .view size) (ptr : s.mem.load (sp+p.off) 8 = some a)
    (base : s.gp GP.rdx = .ok a) (ix : s.gp GP.rcx = .ok i) (lt : i < xs.length) :
    s.address (access false 4 2 1 0).address = .ok (a+i*4) ∧
    s.mem.load (a+i*4) 4 = some (BIR.Generic.sliceWord xs i) := by
  obtain ⟨_,addr,_,_,all⟩ := live_view live fmt
  cases Option.some.inj (addr.symm.trans ptr)
  have hit := all i lt
  have limit := (ByteMap.load_allowed hit (by decide : 0 < 4)).1
  have hi := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) limit
  have eq := effective (s := s) (w := 32) (base := 2) (addr := a) (by decide) false
    (by decide : 0 < 2^31) base ix (by rw [Nat.zero_add]; exact hi)
  rw [Nat.zero_add] at eq
  exact ⟨eq,hit⟩

theorem live_word (h : represents ts args m sp p (.word x) = true)
    (fmt : p.fmt = .word w) : m.load (sp+p.off) 8 = some x ∧ x < 2^w := by
  unfold represents at h
  rw [fmt] at h
  obtain ⟨_,values,hit⟩ := (Option.any_eq_true _ _).mp h
  simp only [chunks,fmt,BIR.Generic.Datum.asWord,guard] at values
  obtain ⟨_,eq,values⟩ := Option.bind_eq_some_iff.mp values
  cases eq
  split at values
  · next valid =>
    cases values
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1,valid⟩
  · contradiction

private theorem all_children {pairs : List (Place × Datum)} {cs : List (List Chunk)}
    (build : pairs.mapM (fun x => chunks ts depth x.1 x.2) = some cs)
    (all : cs.all (fun xs => xs.all (present m sp)) = true) :
    ∀ pair ∈ pairs, ∃ parts, chunks ts depth pair.1 pair.2 = some parts ∧
      parts.all (present m sp) = true := by
  induction pairs generalizing cs with
  | nil => intro _ bad; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at build
    obtain ⟨_,head,build⟩ := Option.bind_eq_some_iff.mp build
    obtain ⟨_,tail,build⟩ := Option.bind_eq_some_iff.mp build
    cases build
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp all
    intro pair mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,head,first⟩
    · exact ih tail rest _ later

-- A product contributes the discriminant (if any) and precisely the
-- chunks for the active children, recursively at their own offsets.
theorem live_product (h : represents ts args m sp p v = true)
    (fmt : p.fmt = .product headSize capacity arms) :
    ∃ f vs ps, fields v = some (f,vs) ∧ p.children ts f = some ps ∧ ps.length = vs.length ∧
      (tag p.off f).all (present m sp) = true ∧
      ∀ pair ∈ ps.zip vs, ∃ cs, chunks ts ts.length pair.1 pair.2 = some cs ∧
        cs.all (present m sp) = true := by
  unfold represents at h
  rw [fmt] at h
  obtain ⟨_,values,hit⟩ := (Option.any_eq_true _ _).mp h
  simp only [chunks,fmt] at values
  obtain ⟨⟨f,vs⟩,data,values⟩ := Option.bind_eq_some_iff.mp values
  obtain ⟨ps,children,values⟩ := Option.bind_eq_some_iff.mp values
  simp only [guard] at values
  split at values
  · next count =>
    obtain ⟨_,_,values⟩ := Option.bind_eq_some_iff.mp values
    obtain ⟨cs,build,values⟩ := Option.bind_eq_some_iff.mp values
    cases values
    rw [List.all_append,List.all_flatten,Bool.and_eq_true] at hit
    exact ⟨f,vs,ps,data,children,count,hit.1,all_children build hit.2⟩
  · contradiction

def live (p : Plan) (args : List Arg) (m : ByteMap) (a : Activation) (get : Values) :=
  (p.find a.fn.id).any fun l => l.homes.all fun (loc,home) =>
    match get loc with
    | none => true
    | some v => represents p.types args m a.alloc.bottom home v

theorem location {get : Values} (ok : live p args m a get = true) (find : p.find a.fn.id = some l)
    (mem : (loc,home) ∈ l.homes) (value : get loc = some v) :
    represents p.types args m a.alloc.bottom home v = true := by
  obtain ⟨_,found,hit⟩ := (Option.any_eq_true _ _).mp ok
  cases Option.some.inj (found.symm.trans find)
  have h := List.all_eq_true.mp hit _ mem
  simp only [value] at h
  exact h

structure Context where
  plan : Plan
  image : Image
  args : List Arg

def suspended (ctx : Context) (m : ByteMap) (child : Activation) :
    List Activation → List (BIR.Saved Datum) → Bool
  | [],[] => true
  | a::as,c::cs =>
    let slot := child.alloc.bottom+(child.fn.frame ctx.image.program).locals
    let key := Label.resume ⟨c.id,c.frame.block,c.frame.pc⟩
    a.fn.id == c.id && slot+8 == a.alloc.bottom &&
      (m.load slot 8).any (fun pc => decide (ctx.image.label pc = some key)) &&
      live ctx.plan ctx.args m a c.frame.get && suspended ctx m a as cs
  | _,_ => false

theorem continuation (ok : suspended ctx m a (b::bs) (c::cs) = true) :
    ∃ pc, m.load (a.alloc.bottom+(a.fn.frame ctx.image.program).locals) 8 = some pc ∧
      ctx.image.label pc = some (.resume ⟨c.id,c.frame.block,c.frame.pc⟩) ∧
      a.alloc.bottom+(a.fn.frame ctx.image.program).locals+8 = b.alloc.bottom ∧
      b.fn.id = c.id ∧ live ctx.plan ctx.args m b c.frame.get = true ∧
      suspended ctx m b bs cs = true := by
  simp only [suspended,Bool.and_eq_true,Nat.beq_eq_true_eq] at ok
  obtain ⟨pc,read,resume⟩ := (Option.any_eq_true _ _).mp ok.1.1.2
  exact ⟨pc,read,of_decide_eq_true resume,ok.1.1.1.2,ok.1.1.1.1,ok.1.2,ok.2⟩

def cut (ctx : Context) (c : Cursor) (k : Site) :=
  match c.frames.stack,c.source.1 with
  | a::rest,.run s =>
    decide (BIR.Generic.point s = k) && a.fn.id == k.definition &&
      a.intact ctx.image.program c.machine && isolated ctx.image ctx.args a &&
      live ctx.plan ctx.args c.machine.core.mem a s.frame.get &&
      suspended ctx c.machine.core.mem a rest s.saved
  | _,_ => false

theorem at_site (ok : cut ctx c k = true) :
    ∃ a rest s, c.frames.stack = a::rest ∧ c.source.1 = .run s ∧ BIR.Generic.point s = k ∧
      a.fn.id = k.definition ∧ (a.fn.frame ctx.image.program).Compliant a.initial a.alloc c.machine ∧
      isolated ctx.image ctx.args a = true ∧ live ctx.plan ctx.args c.machine.core.mem a s.frame.get = true ∧
      suspended ctx c.machine.core.mem a rest s.saved = true := by
  unfold cut at ok
  split at ok
  · next a rest s stack src =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at ok
    exact ⟨a,rest,s,stack,src,ok.1.1.1.1.1,ok.1.1.1.1.2,compliant ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩
  · contradiction

end Oath.X64.Structural.Storage
