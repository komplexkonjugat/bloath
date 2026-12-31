import Oath.Wasm.LLVM.Optimized.Footprint

namespace Oath.Wasm.LLVM.Optimized
open Loops (T Image)
open Structural.Linear (copied can_copy can_store)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Context where
  image : Image
  spec : Spec
  policy : Policy
  cuts : Cuts

namespace Context
def w (c : Context) := c.policy.stack
-- LLVM can leave the global unchanged in a leaf using its 128-byte
-- red zone. Its lower bound still lies inside the authorized window.
def floor (c : Context) (s : T) (l : Layout) :=
  if l.redZone then [word .i32 (max c.w.low (l.ceiling c.w - 128))] else s.globals

def owns (c : Context) (s : T) (l : Layout) (a n : Nat) :=
  c.w.contains (c.floor s l) (l.ceiling c.w) a n

def Rule (c : Context) (s : T) (l : Layout) (op : Instr) (z : T × Layout) :=
  ∀ ρ, On c.cuts ρ → ∀ m, Live c.image c.w c.spec l ρ m →
    ∃ u, Live c.image c.w c.spec z.2 ρ u ∧
      ((s.machine c.image m).cursor ρ).execute op = some (.tick (z.1.state c.image u ρ))

def model (ρ : Env) (m : Memory) : Loops.Model := ⟨ρ,[],fun _ _ => 0,fun _ => m⟩

theorem popAt {s : T} (p : Image) (ρ : Env) (m : Memory) {args rest : List V}
    (eq : s.frame.stack = args ++ rest) :
    operands (args.map V.ty) ((s.machine p m).cursor ρ).frame.stack =
      some (args.map (V.eval ρ),rest.map (V.eval ρ)) :=
  s.popAt p (model ρ m) eq

def load (c : Context) (s : T) (l : Layout) (arg : MemArg) :
    Build (c.Rule s l (.access 0x2d arg)) :=
  match eq : s.frame.stack with
  | ⟨.i32,x⟩::xs => do
    let b ← locate c.cuts l x arg.offset
    let r := b.val.1
    let i := b.val.2
    let v := r.buf.get i
    if h : c.owns s l r.base r.buf.len ∧ s.stop = none then
      return ⟨(s.stack (⟨.i32,v⟩::xs),l),by
        intro ρ ok m live
        refine ⟨m,live,?_⟩
        let k := (s.machine c.image m).cursor ρ
        let a := word .i32 (x.eval ρ)
        have q : operands [.i32] k.frame.stack = some ([a],xs.map (V.eval ρ)) :=
          popAt (s := s) c.image ρ m (args := [⟨.i32,x⟩]) eq
        obtain ⟨addr,lt⟩ := b.property.2 ρ ok
        have hit : m.load (a.bits+arg.offset) 1 = some (v.eval ρ) := by
          rw [show a.bits+arg.offset = r.base+i.eval ρ from addr,show v.eval ρ = _ from r.buf.correct i ρ]
          have hit := (live.arrays r b.property.1 _ lt).1
          change m.load (r.base+1*i.eval ρ) 1 = _ at hit
          rw [Nat.one_mul] at hit; exact hit
        have eff : effect k.store.module k.frame.fn.sig k.frame.fn.body (.access 0x2d arg) =
            some ⟨[.i32],[.i32]⟩ := rfl
        change k.perform (.access 0x2d arg) = _
        delta Cursor.perform
        rw [bind_at eff,bind_at q]
        change k.access ⟨[.i32],[.i32]⟩ m 0x2d arg [a] = _
        delta Cursor.access
        rw [ite_eq_left (show 0x2d < 0x36 by decide)]
        change (do
          let some n := m.load (a.bits+arg.offset) 1 | return k.fault .memory
          k.emit ⟨[.i32],[.i32]⟩ [word .i32 (V128.widen 32 8 n false)]) = _
        rw [hit]
        simp only [Cursor.emit,Effect.apply,q,T.state,T.stack,h.2]; rfl⟩
    else none
  | _ => none

theorem writeAt {s : T} {p : Image} {m u : Memory} {ρ : Env} {x y : E} {k : Nat}
    {arg : MemArg} (eq : s.frame.stack = [⟨.i32,y⟩,⟨.i32,x⟩]) (op : k = 0x36 ∨ k = 0x3a)
    (running : s.stop = none) (logs : List (Nat × Nat))
    (put : m.store ((word .i32 (x.eval ρ)).bits+arg.offset) (2^scalarAlign k)
      (word .i32 (y.eval ρ)).bits = some u)
    (log : (if k = 0x36 then
      ((word .i32 (x.eval ρ)).bits+arg.offset,(word .i32 (y.eval ρ)).bits)::s.log.take 3
      else s.log) = logs) :
    ((s.machine p m).cursor ρ).execute (.access k arg) =
      some (.tick (({s.stack [] with log := logs} : T).state p u ρ)) := by
  let c := (s.machine p m).cursor ρ
  let a := word .i32 (x.eval ρ)
  let b := word .i32 (y.eval ρ)
  have q : operands [.i32,.i32] c.frame.stack = some ([b,a],[]) :=
    popAt (s := s) p ρ m (args := [⟨.i32,y⟩,⟨.i32,x⟩]) (rest := []) eq
  have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.access k arg) =
      some ⟨[.i32,.i32],[]⟩ := by rcases op with rfl|rfl <;> rfl
  change c.perform (.access k arg) = _
  delta Cursor.perform
  rw [bind_at eff,bind_at q]
  change c.access ⟨[.i32,.i32],[]⟩ m k arg [b,a] = _
  delta Cursor.access
  rw [ite_eq_right (show ¬k < 0x36 by rcases op with rfl|rfl <;> decide)]
  change c.commit _ (m.store (a.bits+arg.offset) (2^scalarAlign k) b.bits)
    (if k = 0x36 then some (a.bits+arg.offset,b.bits) else none) = _
  rw [put,← log]
  delta Cursor.commit
  rcases op with rfl|rfl <;> simp only [T.state,T.stack,running,Cursor.emit,Cursor.withStore,
    Effect.apply,q,ite_true,show (0x3a : Nat) ≠ 0x36 by decide,ite_false] <;> rfl

def store (c : Context) (s : T) (l : Layout) (arg : MemArg) :
    Build (c.Rule s l (.access 0x3a arg)) :=
  match eq : s.frame.stack with
  | [⟨.i32,y⟩,⟨.i32,x⟩] => do
    let b ← locate c.cuts l x arg.offset
    let r := b.val.1
    let i := b.val.2
    if h : c.owns s l r.base r.buf.len ∧ s.stop = none ∧ y.hi < 256 ∧
        r.base+r.buf.len ≤ c.image.mem.size then
      let next := Region.mk r.base (r.buf.save i y h.2.2.1)
      return ⟨(s.stack [],Live.insert l next),by
        intro ρ ok m live
        obtain ⟨addr,lt⟩ := b.property.2 ρ ok
        have room : r.base+i.eval ρ+1 ≤ m.size := by
          rw [Nat.add_assoc,live.room]
          exact Nat.le_trans (Nat.add_le_add_left lt _) h.2.2.2
        obtain ⟨u,put⟩ := can_store room (y.eval ρ)
        have small := E.small ρ h.2.2.1
        obtain ⟨patch,cells⟩ := Loops.update (live.arrays r b.property.1) lt small put
        refine ⟨u,live.inserted next patch (Window.patch h.1 patch) cells,
          writeAt (arg := arg) eq (.inr rfl) h.2.1 s.log ?_ rfl⟩
        rw [addr,show (word .i32 (y.eval ρ)).bits = _ from
          Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 256 < 2^32))]
        exact put⟩
    else none
  | _ => none

def report (c : Context) (s : T) (l : Layout) (arg : MemArg) :
    Build (c.Rule s l (.access 0x36 arg)) :=
  match eq : s.frame.stack with
  | [⟨.i32,.num y⟩,⟨.i32,.num x⟩] =>
    let a := (word .i32 x).bits+arg.offset
    let v := (word .i32 y).bits
    match hit : l.shadow.store a 4 v with
    | none => none
    | some shadow =>
      if h : c.spec.base ≤ a ∧ a+4 ≤ c.spec.base+20 ∧ s.stop = none then
        let logs := (a,v)::s.log.take 3
        some ⟨({s.stack [] with log := logs},{l with shadow,reports := (a,v)::l.reports,regions := []}),by
          intro ρ _ m live
          have room : a+4 ≤ m.size := by
            rw [Memory.size,live.bytes.pages]; exact (Memory.replace_bound hit).1
          obtain ⟨u,put⟩ := can_store room v
          exact ⟨u,live.publicStore h.1 h.2.1 hit put,
            writeAt (arg := arg) eq (.inl rfl) h.2.2 logs put rfl⟩⟩
      else none
  | _ => none

theorem bulkAt {s : T} {p : Image} {m u : Memory} {ρ : Env} {a b n : Nat}
    (eq : s.frame.stack = [⟨.i32,.num n⟩,⟨.i32,.num b⟩,⟨.i32,.num a⟩]) (running : s.stop = none)
    (copy : Bool) (put : (if copy then m.copy else m.fill) (word .i32 a).bits (word .i32 b).bits
      (word .i32 n).bits = some u) :
    ((s.machine p m).cursor ρ).execute (if copy then .memoryCopy else .memoryFill) =
      some (.tick ((s.stack []).state p u ρ)) := by
  let c := (s.machine p m).cursor ρ
  let v := word .i32
  have q : operands [.i32,.i32,.i32] c.frame.stack = some ([v n,v b,v a],[]) :=
    popAt (s := s) p ρ m (args := [⟨.i32,.num n⟩,⟨.i32,.num b⟩,⟨.i32,.num a⟩]) (rest := []) eq
  let op : Instr := if copy then .memoryCopy else .memoryFill
  have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body op =
      some ⟨[.i32,.i32,.i32],[]⟩ := by cases copy <;> rfl
  have go : c.commit ⟨[.i32,.i32,.i32],[]⟩ (some u) =
      some (.tick ((s.stack []).state p u ρ)) := by
    delta Cursor.commit
    simp only [T.state,T.stack,running,Cursor.emit,Cursor.withStore,Effect.apply,q]; rfl
  rw [show c.execute op = c.perform op by cases copy <;> rfl]
  delta Cursor.perform
  rw [bind_at eff,bind_at q]
  rw [← put] at go
  cases copy <;> exact go

def bulk (c : Context) (s : T) (l : Layout) (copy : Bool) :
    Build (c.Rule s l (if copy then .memoryCopy else .memoryFill)) :=
  match eq : s.frame.stack with
  | [⟨.i32,.num k⟩,⟨.i32,.num y⟩,⟨.i32,.num x⟩] => do
    let n := (word .i32 k).bits
    let a := (word .i32 x).bits
    let b := (word .i32 y).bits
    if h : c.owns s l a n ∧ a+n ≤ c.image.mem.size ∧ s.stop = none then
      if op : copy = true then
        let r ← l.regions.attach.find? fun z => decide (z.val.base = b ∧ z.val.buf.len = n)
        if good : r.val.base = b ∧ r.val.buf.len = n ∧ c.owns s l b n ∧
            b+n ≤ c.image.mem.size ∧ disjoint a n b n then
          let dst := Region.mk a r.val.buf
          return ⟨(s.stack [],Live.insert l dst),by
            intro ρ _ m live
            have room : a+n ≤ m.size := by rw [live.room]; exact h.2.1
            obtain ⟨u,hit⟩ := can_copy room (show b+n ≤ m.size by rw [live.room]; exact good.2.2.2.1)
            have patch := copied hit
            have src := live.arrays _ r.property
            unfold Region.live at src
            rw [good.1] at src
            have cells := src.move patch room (by
              rw [good.2.1,show Structural.Linear.Lane.byte.bytes = 1 from rfl,Nat.one_mul]
              exact Nat.le_refl _)
            refine ⟨u,live.inserted dst ?_ (Window.patch h.1 patch.toPatch) cells,
              bulkAt eq h.2.2 copy (by rw [op]; exact hit)⟩
            change Structural.Linear.Patch m u a r.val.buf.len
            rw [good.2.1]; exact patch.toPatch⟩
        else none
      else if small : b < 256 then
        let dst := Region.mk a (.fill n (.num b) small)
        return ⟨(s.stack [],Live.insert l dst),by
          intro ρ _ m live
          have room : a+n ≤ m.size := by rw [live.room]; exact h.2.1
          have can : ∃ u, m.fill a b n = some u := by
            unfold Memory.fill Memory.replace; rw [ite_eq_left room]; exact ⟨_,rfl⟩
          obtain ⟨u,hit⟩ := can
          obtain ⟨patch,cells⟩ := Loops.filled small hit
          exact ⟨u,live.inserted dst patch (Window.patch h.1 patch) cells,
            bulkAt eq h.2.2 copy (by rw [ite_eq_right op]; exact hit)⟩⟩
      else none
    else none
  | _ => none

end Context
end Oath.Wasm.LLVM.Optimized
