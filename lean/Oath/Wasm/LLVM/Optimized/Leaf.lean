import Oath.Wasm.LLVM.Optimized.Memory

/- LLVM can lower a small zero fill to descending v128 stores. A single
   store initializes exactly sixteen bytes. Only adjacent, independently
   initialized zeros can extend the range for a dynamic byte index. -/
namespace Oath.Wasm.LLVM.Optimized.Context
open Loops (T Image)
open Structural.Linear (Cells Patch can_store)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

def literal (c : Context) (s : T) (l : Layout) (bs : Bytes) :
    Build (c.Rule s l (.simd 12 (.raw bs))) :=
  if h : s.stop = none then
    some ⟨(s.push ⟨.v128,.num (little bs)⟩,l),by
      intro ρ _ m live
      refine ⟨m,live,?_⟩
      simp only [T.state,T.stack,T.push,h]
      rfl⟩
  else none

def suffix (c : Context) (l : Layout) (base : Nat) :
    {n : Nat // ∀ ρ m, Live c.image c.w c.spec l ρ m → Cells m base .byte n (fun _ => 0)} :=
  match eq : l.regions with
  | r::_ =>
    if h : r.base = base ∧ r.buf.zero then
      ⟨r.buf.len,by
        intro ρ m live
        have a := live.arrays r (by rw [eq]; exact .head _)
        unfold Region.live at a
        rw [h.1,funext (r.buf.cleared h.2 ρ)] at a
        exact a⟩
    else ⟨0,fun _ _ _ _ bad => nomatch bad⟩
  | [] => ⟨0,fun _ _ _ _ bad => nomatch bad⟩

theorem zeros {m u : Memory} {a n : Nat} (hit : m.store a 16 0 = some u)
    (rest : Cells m (a+16) .byte n (fun _ => 0)) :
    Patch m u a (16+n) ∧ Cells u a .byte (16+n) (fun _ => 0) := by
  have fill : m.fill a 0 16 = some u := by
    simpa only [Memory.store,Memory.fill,Nat.zero_div] using hit
  obtain ⟨patch,head⟩ := Loops.filled (by decide) fill
  refine ⟨patch.extend (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_add_right ..) _),?_⟩
  intro i hi
  rcases Nat.lt_or_ge i 16 with lo|ge
  · exact head i lo
  · have tail := rest.keep patch (.inr (Nat.le_refl _)) (i-16)
      (Nat.sub_lt_left_of_lt_add ge hi)
    rw [show Structural.Linear.Lane.byte.bytes = 1 from rfl,Nat.one_mul,Nat.add_assoc,
      Nat.add_sub_of_le ge] at tail
    rw [show Structural.Linear.Lane.byte.bytes = 1 from rfl,Nat.one_mul]
    exact tail

theorem clearAt {s : T} {p : Image} {m u : Memory} {ρ : Env} {x : Nat} {arg : MemArg}
    (eq : s.frame.stack = [⟨.v128,.num 0⟩,⟨.i32,.num x⟩]) (running : s.stop = none)
    (put : m.store ((word .i32 x).bits+arg.offset) 16 0 = some u) :
    ((s.machine p m).cursor ρ).execute (.simd 11 (.memory arg)) =
      some (.tick ((s.stack []).state p u ρ)) := by
  let c := (s.machine p m).cursor ρ
  let a := word .i32 x
  have q : operands [.v128,.i32] c.frame.stack = some ([word .v128 0,a],[]) :=
    popAt (s := s) p ρ m (args := [⟨.v128,.num 0⟩,⟨.i32,.num x⟩]) (rest := []) eq
  have eff : effect c.store.module c.frame.fn.sig c.frame.fn.body (.simd 11 (.memory arg)) =
      some ⟨[.v128,.i32],[]⟩ := rfl
  change c.perform (.simd 11 (.memory arg)) = _
  delta Cursor.perform
  rw [bind_at eff,bind_at q]
  change c.commit ⟨[.v128,.i32],[]⟩ (m.store (a.bits+arg.offset) 16 0) = _
  rw [put]
  delta Cursor.commit
  simp only [T.state,T.stack,running,Cursor.emit,Cursor.withStore,Effect.apply,q]
  rfl

def clear (c : Context) (s : T) (l : Layout) (arg : MemArg) :
    Build (c.Rule s l (.simd 11 (.memory arg))) :=
  match eq : s.frame.stack with
  | [⟨.v128,.num 0⟩,⟨.i32,.num x⟩] =>
    let a := (word .i32 x).bits+arg.offset
    let r := c.suffix l (a+16)
    let next : Region := ⟨a,.fill (16+r.val) (.num 0) (by decide)⟩
    let red := s.globals.head? == some (word .i32 (l.ceiling c.w))
    let frame := {l with redZone := red}
    if h : c.owns s frame a (16+r.val) ∧ a+16 ≤ c.image.mem.size ∧ s.stop = none then
      some ⟨(s.stack [],Live.insert frame next),by
        intro ρ _ m live
        obtain ⟨u,put⟩ := can_store (show a+16 ≤ m.size by rw [live.room]; exact h.2.1) 0
        obtain ⟨patch,cells⟩ := zeros put (r.property ρ m live)
        have old : Live c.image c.w c.spec frame ρ m :=
          ⟨live.bytes,live.publicBytes,live.clean,live.arrays⟩
        exact ⟨u,old.inserted next patch (Window.patch h.1 patch) cells,
          clearAt eq h.2.2 put⟩⟩
    else none
  | _ => none

end Oath.Wasm.LLVM.Optimized.Context
