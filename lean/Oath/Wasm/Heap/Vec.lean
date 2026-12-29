import Oath.Wasm.Heap.Effect

namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR.Generic (Values Datum World Instruction execute Resize putWord)
set_option backward.match.sparseCases false

variable {p : Program} {d : Map} {c : Site} {ls : Locals} {r : Ram} {s : BIR.Generic.State}
  {w : World} {row : Instruction} {x y : Atom} {v : Vec} {a : Nat → Datum}
  {src count b n k slot dst : Nat} {q : Line}

theorem Region.wide (h : Region b k) : b < 2^64 := widen32 (Nat.le_of_lt h.ptr)

theorem alloc_args (val : Known c ls d.top x n) :
    Flow c r ls [] (allocArgs x) r ls (alloc n).args :=
  ((Flow.lit (by decide : 0 < 2^64)).seq (.lit (by decide : 0 < 2^64))).seq val.read

theorem new_effect (h : Row p c r ls s w row d) (act : row.action = .empty dst (.word 8))
    (noneLive : d.owner = none) :
    Effect p c r ls s w row (newLine d dst (.lit 0) []) := by
  let a : Nat → Datum := fun _ => .other []
  have zero : Known c ls d.top (.lit 0) 0 := ⟨by decide,rfl⟩
  refine .call (v := assign s.frame.get (.reg dst) (.buffer (.word 8) 0 a))
    (alloc 0) ?_ ⟨by decide,.inl ⟨rfl,rfl,rfl⟩⟩ (alloc_args zero) ?_
  · simp only [execute,act]; rfl
  intro ptr m grant change _
  have region : Region ptr 0 := grant.1
  change m = r.mem at change
  subst m
  refine ⟨_,_,Flow.set h.ty,.refl ..,?_⟩
  exact (h.live.bump ptr).buffer noneLive
    ⟨fresh h.ty region.wide,zero.bump _,zero.bump _,region,Nat.le_refl _,
      fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩ _

theorem filled_effect (h : Row p c r ls s w row d)
    (act : row.action = .resize (.filled dst count src 8)) (noneLive : d.owner = none)
    (len : d.num count = some x) (val : d.num src = some y) :
    Effect p c r ls s w row (newLine d dst x (fill (.localAt d.top) y x)) := by
  obtain ⟨n,index,kn⟩ := h.index len
  obtain ⟨z,value,kz,lt⟩ := h.byte val (fun bad => by
    simp [execute,act,Resize.eval,index,bad])
  refine .call (v := assign s.frame.get (.reg dst) (.buffer (.word 8) n (fun _ => .word z)))
    (alloc n) ?_ ⟨kn.1,.inl ⟨rfl,rfl,rfl⟩⟩ (alloc_args kn) ?_
  · simp [execute,act,Resize.eval,index,value]; rfl
  intro ptr m grant change _
  have region : Region ptr n := grant.1
  change m = r.mem at change
  subst m
  have kp := fresh (ls := ls) h.ty region.wide
  obtain ⟨u,flow,patch,cells⟩ := fill_bytes (r := r) kp (kz.bump ptr) (kn.bump ptr) region lt h.room
  exact ⟨u,_,(Flow.set h.ty).seq flow,patch,((h.live.heap noneLive patch).bump ptr).buffer
    (b := ⟨.localAt d.top,x,x⟩)
    noneLive ⟨kp,kn.bump _,kn.bump _,region,Nat.le_refl _,cells⟩ _⟩

theorem shorten_live (h : Row p c r ls s w row d)
    (buf : Buffer c ls r.mem d.top v b n k a) (free : (d.erase (.slot slot)).owner = none)
    {l : Nat} (le : l ≤ n) :
    Live (shorten d slot v) c (put ls d.top (raw l)) r.mem
      (assign s.frame.get (.slot slot) (.buffer (.word 8) l a)) := by
  rw [← reset]
  exact ((h.live.erase (.slot slot)).bump l).buffer (b := {v with len := .localAt d.top}) free
    ⟨buf.ptr.bump _,fresh h.ty (Nat.lt_of_le_of_lt le buf.len.1),buf.cap.bump _,
      buf.room,Nat.le_trans le buf.size,buf.cells.take le⟩ _

theorem truncate_effect (h : Row p c r ls s w row d)
    (act : row.action = .resize (.truncate slot count 8)) (get : d.vec slot = some v)
    (len : d.num count = some x) :
    Effect p c r ls s w row (line (shorten d slot v) (minimum v.len x ++ set d.top)) := by
  obtain ⟨_,free,b,n,k,a,hit,buf⟩ := h.live.vec (Map.vector get)
  obtain ⟨l,index,kn⟩ := h.index len
  refine .next ?_ ((buf.len.min kn).seq (.set h.ty)) (.refl ..)
    (shorten_live h buf free (Nat.min_le_left n l))
  simp [execute,act,Resize.eval,buf.owner hit,index]; rfl

theorem push_effect (h : Row p c r ls s w row d)
    (act : row.action = .resize (.push slot src 8)) (get : d.vec slot = some v)
    (val : d.num src = some y) :
    Effect p c r ls s w row (pushLine d slot v y) := by
  obtain ⟨_,free,b,n,k,a,hit,buf⟩ := h.live.vec (Map.vector get)
  obtain ⟨z,value,kz,lt⟩ := h.byte val (fun bad => by
    simp [execute,act,Resize.eval,buf.owner hit,bad])
  have hi : n+1 < 2^64 := widen32 (Nat.lt_of_le_of_lt buf.size buf.room.count)
  have one : Known c ls d.top (.lit 1) 1 := ⟨by decide,rfl⟩
  refine .call (v := assign s.frame.get (.slot slot) (.buffer (.word 8) (n+1) (putWord a n z)))
    (grow b k (n+1)) ?_ ⟨hi,.inr ⟨.inl rfl,buf.room⟩⟩
    ((buf.ptr.read.seq buf.cap.read).seq (buf.len.add one hi)) ?_
  · simp [execute,act,Resize.eval,buf.owner hit,value,guard,hi]; rfl
  intro ptr m grant change copyPatch
  have region : Region ptr (n+1) := grant.1
  have cp : Copy r.mem m ptr b (min k (n+1)) := change
  have tail : ptr+n+1 ≤ m.size := by
    rw [Nat.add_assoc]; exact region.bounded (Patch.room copyPatch h.room)
  obtain ⟨u,save⟩ := can_store tail z
  have saved : Patch m u heapStart heapBytes := (replaced save).extend
    (Nat.le_trans region.1 (Nat.le_add_right ..)) (by rw [Nat.add_assoc]; exact region.2.2)
  have old := buf.cells.move cp
    (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right ..) _) (region.bounded h.room))
    (Nat.le_min.mpr ⟨buf.size,Nat.le_succ _⟩)
  have cells : Content u ptr (n+1) (putWord a n z) :=
    old.store (fun _ lt ne => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) ne) lt save
  have kp := fresh (ls := ls) h.ty region.wide
  have write := kp.store (r := {r with mem := m}) (buf.len.bump ptr) (kz.bump ptr) save
  have step := (buf.len.bump ptr).add (r := {r with mem := u}) (xs := []) (one.bump ptr) hi
  refine ⟨u,_,(((Flow.set h.ty).seq write).seq step).seq (.set h.ty'),saved,?_⟩
  have keep := ((h.live.erase (.slot slot)).heap free (copyPatch.trans saved)).bump ptr
  rw [← reset]
  exact (keep.bump (n+1)).buffer
    (b := ⟨.localAt d.top,.localAt (d.top+1),.localAt (d.top+1)⟩) free
    ⟨kp.bump _,fresh h.ty' hi,fresh h.ty' hi,region,Nat.le_refl _,cells⟩ _

theorem drop_effect (h : Row p c r ls s w row d) (act : row.action = .drop slot)
    (low : dropSlot d slot = some q) : Effect p c r ls s w row q := by
  obtain ⟨t,hit,eq⟩ := Option.bind_eq_some_iff.mp low
  have live := h.live.erase (.slot slot)
  have run : execute p.code w.mode s w.memory row =
      .tick (.run (resumeAt s none (erase s.frame.get (.slot slot)))) w.memory := by
    simp only [execute,act]; rfl
  cases t <;> cases eq
  · exact .next run .nil (.refl ..) live
  · exact .next run .nil (.refl ..) live
  · obtain ⟨_,_,b,n,k,a,_,buf⟩ := h.live.vec hit
    refine .call (free b k) run ⟨by exact (by decide : 0 < 2^64),.inr ⟨.inr ⟨rfl,rfl⟩,buf.room⟩⟩
      ((buf.ptr.read.seq buf.cap.read).seq (.lit (by decide : 0 < 2^64))) ?_
    intro ptr m _ change _
    change m = r.mem at change
    subst m
    exact ⟨_,_,Flow.set h.ty,.refl ..,live.bump ptr⟩

end Oath.Wasm.Structural.Heap
