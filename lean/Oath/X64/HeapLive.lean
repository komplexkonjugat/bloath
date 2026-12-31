import Oath.X64.HeapEmit

/- The installation fixes the entire stack reservation, including room
   for service return words. Neither a future activation nor a later
   allocation may reuse an address belonging to the other region. -/
namespace Oath.X64.Structural.Heap
open Oath.BIR (Loc)
open Oath.BIR.Opt.Release (Arg)
open Oath.BIR.Generic (Datum Config Values Site)
open Storage (stride)
set_option backward.match.sparseCases false

structure Host extends Storage.Host where
  imports : Imports
  floor : Nat
  policy : Policy

def views (args : List Arg) : List Area := args.filterMap fun
  | .word _ => none
  | .view a xs => some ⟨a,4*xs.length⟩

def services (i : Imports) := [page i.alloc,page i.realloc,page i.free]

def stack (h : Host) (sp : Nat) : Area :=
  ⟨h.floor,sp-h.floor+8+8*((h.args.flatMap Storage.raw).length-6)⟩

def reserved (h : Host) (p : Plan) (base size sp : Nat) : List Area :=
  [stack h sp,h.tls.block,pages base size,pages h.imports.pool p.pool.bytes.length] ++
    services h.imports ++ views h.args

def runtime (h : Host) (p : Plan) (base size sp : Nat) : Runtime :=
  ⟨reserved h p base size sp,h.tls.block.base+h.tls.code,h.policy⟩

def readOnly (m : ByteMap) (addr : Nat) (bs : Octets) :=
  bs.zipIdx.all fun (b,i) => (m.cell (addr+i)).any fun c =>
    decide (c.byte = b) && c.r && !c.w && !c.x

theorem constant_byte (h : readOnly m addr bs = true) (mem : (b,i) ∈ bs.zipIdx) :
    ∃ c, m.cell (addr+i) = some c ∧ c.byte = b ∧ c.r = true ∧ c.w = false ∧ c.x = false := by
  obtain ⟨c,hit,props⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp h _ mem)
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at props
  exact ⟨c,hit,props.1.1.1,props.1.1.2,props.1.2,props.2⟩

def domain (h : Host) (base : Nat) (p : Plan) (t : Text) (sp stop : Nat) :=
  let code := pages base t.listing.bytes.length
  let ro := pages h.imports.pool p.pool.bytes.length
  let data := [stack h sp,h.tls.block] ++ views h.args
  h.floor ≤ sp && h.imports.valid code ro && (h.imports.service stop).isNone &&
    Storage.regions (stack h sp) h.tls.block code h.args &&
    data.all (fun a => a.separate ro && (services h.imports).all (a.separate ·)) &&
    decide (h.start.core.regs.read GP.r10 = some (h.tls.block.base+h.tls.code)) &&
    readOnly h.start.core.mem h.imports.pool p.pool.bytes

structure Context where
  plan : Plan
  image : Image
  host : Host
  sp : Nat

def Context.rt (ctx : Context) :=
  runtime ctx.host ctx.plan ctx.image.base ctx.image.code.listing.bytes.length ctx.sp

def prepare (base : Nat) (p : Plan) (t : Text) (h : Host) : Option Context := do
  let e ← Storage.prepare base p.toPlan t h.toHost
  let sp ← h.start.core.regs.read GP.rsp
  guard (domain h base p t sp e.stop)
  return ⟨p,e,h,sp⟩

theorem prepared (ok : prepare base p t h = some ctx) :
    Storage.prepare base p.toPlan t h.toHost = some ctx.image ∧ ctx.plan = p ∧ ctx.host = h ∧
    h.start.core.regs.read GP.rsp = some ctx.sp ∧ domain h base p t ctx.sp ctx.image.stop = true ∧
    readOnly h.start.core.mem h.imports.pool p.pool.bytes = true ∧
    ctx.rt = runtime h p base t.listing.bytes.length ctx.sp := by
  obtain ⟨e,prep,h₁⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sp,rsp,h₁⟩ := Option.bind_eq_some_iff.mp h₁
  simp only [guard] at h₁
  split at h₁
  · next valid =>
    cases h₁
    refine ⟨prep,rfl,rfl,rsp,valid,(Bool.and_eq_true_iff.mp valid).2,?_⟩
    obtain ⟨_,code,_,_,addr,_⟩ := Storage.prepared prep
    change runtime h p e.base e.code.listing.bytes.length sp = _
    rw [addr,code]
  · contradiction

def Context.protectedState (ctx : Context) (x : Cpu) (xs : Frames) :=
  let h := ctx.host
  let e := ctx.image
  decide (x.machine.core.regs.read GP.r10 = some ctx.rt.tls) &&
    xs.stack.all (fun a => h.floor+8 ≤ a.alloc.bottom &&
      a.alloc.bottom+(a.fn.frame e.program).locals ≤ ctx.sp && Storage.isolated e h.args a) &&
    Storage.immutable x.machine.core.mem h.args &&
    readOnly x.machine.core.mem h.imports.pool ctx.plan.pool.bytes

def textLive (pool : Pool) (base : Nat) (m : ByteMap) (atHome : Nat) (xs : List Nat) :=
  (Pool.find base xs pool).any fun ptr =>
    decide (m.load atHome 8 = some ptr ∧ m.load (atHome+8) 8 = some xs.length) &&
    (List.range xs.length).all fun i => decide (m.load (ptr+i) 1 = some (BIR.Generic.sliceWord xs i))

theorem live_text (ok : textLive pool base m off xs = true) :
    ∃ ptr, Pool.find base xs pool = some ptr ∧ m.load off 8 = some ptr ∧
      m.load (off+8) 8 = some xs.length ∧ ∀ i, i < xs.length →
        m.load (ptr+i) 1 = some (BIR.Generic.sliceWord xs i) := by
  obtain ⟨ptr,found,h⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨pair,all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨addr,len⟩ := of_decide_eq_true pair
  exact ⟨ptr,found,addr,len,fun _ lt =>
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_range.mpr lt))⟩

def elements (m : ByteMap) (ptr w n : Nat) (a : Nat → Datum) :=
  (List.range n).all fun i => match a i with
    | .word v => decide (v < 2^w ∧ m.load (ptr+i*stride w) (stride w) = some v)
    | _ => false

def buffer (m : ByteMap) (off w n : Nat) (a : Nat → Datum) : Option Blocks := do
  let ptr ← m.load off 8
  let cap ← m.load (off+16) 8
  guard (m.load (off+8) 8 = some n ∧ n ≤ cap ∧ cap*stride w < 2^64 ∧
    elements m ptr w n a = true)
  if cap = 0 then guard (ptr = 0); return []
  let b := Block.mk ptr (cap*stride w)
  guard (0 < ptr && b.area.accessible m (fun c => c.r && ByteMap.writable c))
  return [b]

theorem live_buffer (ok : buffer m off w n a = some bs) :
    ∃ ptr cap, m.load off 8 = some ptr ∧ m.load (off+8) 8 = some n ∧
      m.load (off+16) 8 = some cap ∧ n ≤ cap ∧ cap*stride w < 2^64 ∧
      (∀ i, i < n → ∃ v, a i = .word v ∧ v < 2^w ∧ m.load (ptr+i*stride w) (stride w) = some v) ∧
      ((cap = 0 ∧ ptr = 0 ∧ bs = []) ∨ (0 < ptr ∧ cap ≠ 0 ∧ bs = [⟨ptr,cap*stride w⟩] ∧
        ∀ p, (Area.mk ptr (cap*stride w)).Has p →
          (m.cell p).any (fun c => c.r && ByteMap.writable c) = true)) := by
  obtain ⟨ptr,addr,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨cap,size,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard] at h
  split at h
  · next good =>
    refine ⟨ptr,cap,addr,good.1,size,good.2.1,good.2.2.1,?_,?_⟩
    · intro i lt
      have hit := List.all_eq_true.mp good.2.2.2 _ (List.mem_range.mpr lt)
      split at hit
      · exact ⟨_,by assumption,of_decide_eq_true hit⟩
      · contradiction
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · next empty =>
        split at h
        · next null => cases h; exact .inl ⟨empty,null,rfl⟩
        · contradiction
      · next nonempty =>
        split at h
        · next valid =>
          cases h
          obtain ⟨pos,can⟩ := Bool.and_eq_true_iff.mp valid
          exact .inr ⟨of_decide_eq_true pos,nonempty,rfl,Area.access_iff.mp can⟩
        · contradiction
  · contradiction

theorem access {s : State} (ok : buffer s.mem off w n a = some bs)
    (ptr : s.mem.load off 8 = some p) (valid : scalar w = true)
    (base : s.gp GP.rdx = .ok p) (ix : s.gp GP.rcx = .ok i) (lt : i < n) :
    (∀ store, s.address (Storage.access store (stride w) 2 1 0).address = .ok (p+i*stride w)) ∧
    ∃ v, a i = .word v ∧ v < 2^w ∧ s.mem.load (p+i*stride w) (stride w) = some v := by
  obtain ⟨_,_,addr,_,_,_,_,all,_⟩ := live_buffer ok
  cases Option.some.inj (addr.symm.trans ptr)
  refine ⟨fun store => ?_,all _ lt⟩
  obtain ⟨_,_,_,hit⟩ := all _ lt
  have pos : 0 < stride w := Nat.le_max_left 1 _
  have hi := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (ByteMap.load_allowed hit pos).1
  have eq := Storage.effective (s := s) (base := 2) (addr := p) valid store
    (by decide : 0 < 2^31) base ix (by rw [Nat.zero_add]; exact hi)
  rw [Nat.zero_add] at eq
  exact eq

def cleared (m : ByteMap) (off : Nat) :=
  decide (m.load off 8 = some 0 ∧ m.load (off+8) 8 = some 0 ∧ m.load (off+16) 8 = some 0)

-- A field read records only the identity of its root in Generic. It
-- creates no target alias, even if the buffer is subsequently moved.
def represented (ctx : Context) (l : Layout) (m : ByteMap) (sp : Nat)
    (x : Loc) (home : Storage.Place) (v : Option Datum) : Option Blocks := do
  let off := sp+home.off
  if home.fmt = vector then
    let w ← ctx.plan.width l x
    match v with
    | some (.buffer (.word bits) n a) => guard (w = bits); buffer m off w n a
    | some (.bufferRef _ (.word bits)) =>
      guard (w = bits ∧ (x matches .reg _) ∧ cleared m off = true)
      return []
    | none => guard (cleared m off); return []
    | _ => none
  else
    match v with
    | none => return []
    | some (.text xs) =>
      guard (home.fmt = string ∧ textLive ctx.plan.pool ctx.host.imports.pool m off xs = true)
      return []
    | some value =>
      guard (Storage.represents ctx.plan.types ctx.host.args m sp home value)
      return []

def live (ctx : Context) (m : ByteMap) (a : Activation) (get : Values) : Option Blocks := do
  let l ← ctx.plan.find a.fn.id
  return (← l.homes.mapM fun (x,home) => represented ctx l m a.alloc.bottom x home (get x)).flatten

theorem location {get : Values} (ok : live ctx m a get = some bs) (find : ctx.plan.find a.fn.id = some l)
    (mem : (x,home) ∈ l.homes) :
    ∃ own, represented ctx l m a.alloc.bottom x home (get x) = some own ∧ ∀ b ∈ own, b ∈ bs := by
  obtain ⟨_,found,h⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj (found.symm.trans find)
  obtain ⟨rows,all,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  let f := fun (pair : Loc × Storage.Place) =>
    represented ctx l m a.alloc.bottom pair.1 pair.2 (get pair.1)
  suffices ∀ xs : List (Loc × Storage.Place), (x,home) ∈ xs → ∀ ys : List Blocks, xs.mapM f = some ys →
      ∃ own, f (x,home) = some own ∧ ∀ b ∈ own, b ∈ ys.flatten from this _ mem _ all
  intro xs
  induction xs with
  | nil => intro bad; contradiction
  | cons hd tl ih =>
    intro inside ys eq
    rw [List.mapM_cons] at eq
    obtain ⟨_,head,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    rcases List.mem_cons.mp inside with rfl|later
    · exact ⟨_,head,fun _ hit => List.mem_append_left _ hit⟩
    · obtain ⟨_,row,sub⟩ := ih later _ tail
      exact ⟨_,row,fun b hit => List.mem_append_right _ (sub b hit)⟩

def suspended (ctx : Context) (m : ByteMap) (child : Activation) :
    List Activation → List (BIR.Saved Datum) → Option Blocks
  | [],[] => some []
  | a::as,c::cs => do
    let slot := child.alloc.bottom+(child.fn.frame ctx.image.program).locals
    let key := Label.resume ⟨c.id,c.frame.block,c.frame.pc⟩
    let pc ← m.load slot 8
    guard (a.fn.id = c.id ∧ slot+8 = a.alloc.bottom ∧ ctx.image.label pc = some key)
    return (← live ctx m a c.frame.get) ++ (← suspended ctx m a as cs)
  | _,_ => none

def accounts (owners bs : Blocks) :=
  decide (owners.Nodup ∧ bs.Nodup) && owners.all (bs.contains ·) && bs.all (owners.contains ·)

theorem unique {owners : Blocks} (h : accounts owners bs = true) :
    owners.Nodup ∧ bs.Nodup ∧ ∀ b, b ∈ owners ↔ b ∈ bs := by
  simp only [accounts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  exact ⟨h.1.1.1,h.1.1.2,fun b => ⟨h.1.2 b,h.2 b⟩⟩

structure Cursor where
  cpu : Cpu
  source : Config
  frames : Frames
  left : Nat

def cut (ctx : Context) (c : Cursor) (k : Site) :=
  let m := c.cpu.machine
  match c.frames.stack,c.source.1 with
  | a::rest,.run s =>
    decide (BIR.Generic.point s = k ∧ a.fn.id = k.definition) &&
      a.intact ctx.image.program m && ctx.protectedState c.cpu c.frames &&
      (live ctx m.core.mem a s.frame.get).any fun bs =>
        (suspended ctx m.core.mem a rest s.saved).any fun other => accounts (bs ++ other) c.cpu.blocks
  | _,_ => false

theorem at_site (ok : cut ctx c k = true) :
    ∃ a rest s bs other, c.frames.stack = a::rest ∧ c.source.1 = .run s ∧ BIR.Generic.point s = k ∧
      a.fn.id = k.definition ∧ (a.fn.frame ctx.image.program).Compliant a.initial a.alloc c.cpu.machine ∧
      ctx.protectedState c.cpu c.frames = true ∧ live ctx c.cpu.machine.core.mem a s.frame.get = some bs ∧
      suspended ctx c.cpu.machine.core.mem a rest s.saved = some other ∧
      accounts (bs ++ other) c.cpu.blocks = true := by
  unfold cut at ok
  split at ok
  · next a rest s stack src =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨bs,first,h⟩ := (Option.any_eq_true _ _).mp ok.2
    obtain ⟨other,tail,all⟩ := (Option.any_eq_true _ _).mp h
    exact ⟨a,rest,s,bs,other,stack,src,ok.1.1.1.1,ok.1.1.1.2,compliant ok.1.1.2,ok.1.2,first,tail,all⟩
  · contradiction

end Oath.X64.Structural.Heap
