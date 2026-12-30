import Oath.Wasm.LLVM.Loops.Owned

namespace Oath.Wasm.LLVM.Loops.Owned
open Structural.Linear (Patch Cells can_store)
open BIR.Generic (bits_range)
set_option backward.match.sparseCases false
variable {a : Owned} {k : Graph}

theorem input_eq (v : Args) (a : Owned) (p : Image) (i : Nat)
    (f g : Nat → Nat) (mem : Nat → Memory) (r : Nat → Nat) :
    (a.inputs p).eval (v.model a i f g mem r) =
      {v.input a p with mem := mem 0} := by
  have n : count.eval (v.model a i f g mem r).env = v.n := Nat.mod_eq_of_lt v.len
  have e : pos.eval (v.model a i f g mem r).env = v.atIx := Nat.mod_eq_of_lt v.raw
  simp only [Ports.eval,inputs,List.map_cons,List.map_nil,Prod.map_apply,id_eq,Cell.value,
    n,e,Args.input]; rfl

theorem state_eq (ok : a.soundShape k) (v : Args) (hit : v.atIx < a.size)
    {i : Nat} {e : E} (r : Model) (u : Nat) (n : count.eval r.env = v.n)
    (ix : pos.eval r.env = v.atIx) (idx : e.eval r.env = i) :
    (a.ports k.p e u).eval r = v.state a k.p i (r.mem u) (r.array u) := by
  have addrEq : a.addr.eval r.env = a.bottom+v.atIx := addressEq ok ix hit
  simp only [ports,Ports.eval,inputs,Args.state,Args.input,List.map_cons,List.map_nil,
    Prod.map_apply,id_eq,Cell.value,n,ix,idx,addrEq]; rfl

theorem live_patch {p : Image} {m u : Memory} {i n : Nat} (fits : Fits p m)
    (h : Patch m u i n) : Fits p u := ⟨h.pages.trans fits.1,h.limit.trans fits.2⟩

def versions (m u : Memory) : Nat → Memory
  | 0 => m
  | _ => u

theorem versions_live {p : Image} {m u : Memory} {i n : Nat} (fits : Fits p m)
    (h : Patch m u i n) (j : Nat) : Fits p (versions m u j) := by
  cases j
  · exact fits
  · exact live_patch fits h

theorem read_valid (ok : a.soundShape k) {v : Args} {i : Nat}
    (hit : v.atIx < a.size) (run : i < v.n) {ms : Nat → Memory} {f g : Nat → Nat}
    (live : Cells (ms 0) a.bottom .byte a.size f) (rest : Nat → Nat) :
    Valid (a.readTest (taken (f v.atIx))) (v.model a i f g ms rest) := by
  let r := v.model a i f g ms rest
  have idx : index.eval r.env = i := Nat.mod_eq_of_lt (Nat.lt_trans run v.len)
  have n : count.eval r.env = v.n := Nat.mod_eq_of_lt v.len
  have e : pos.eval r.env = v.atIx := Nat.mod_eq_of_lt v.raw
  have w : watch.eval r.env = f v.atIx := Nat.mod_eq_of_lt (live _ hit).2
  change Valid _ r
  refine append.mpr ⟨peek_valid ok live e hit w,
    cons.mpr ⟨testYes (by rw [idx,n]; exact run),cons.mpr ⟨?_,cons.mpr ⟨congrArg taken w,empty _⟩⟩⟩⟩
  rw [Law.holds,lt,E.make_eval,Op.eval,E.eval,w,test_lt]
  cases f v.atIx <;> rfl

theorem replacement_raw (a : Owned) (i : Nat) (f : Nat → Nat) :
    a.replacement i f < 256 := by
  unfold replacement
  split
  · exact Nat.mod_lt _ (by decide)
  · exact bits_range ..

theorem write_valid (ok : a.soundShape k) {v : Args} {i : Nat}
    (run : i < v.n) (le : v.n ≤ a.capacity) {m u : Memory} {f : Nat → Nat}
    (live : Cells m a.bottom .byte a.size f)
    (store : m.store (a.bottom+a.slot i) 1 (a.replacement i f) = some u) (rest : Nat → Nat) :
    Valid a.writes (v.model a i f (BIR.storeByte f (a.slot i) (a.replacement i f))
      (versions m u) rest) := by
  let g := BIR.storeByte f (a.slot i) (a.replacement i f)
  let r := v.model a i f g (versions m u) rest
  have h := Nat.lt_of_lt_of_le run le
  have raw := Nat.lt_trans run v.len
  have idx : index.eval r.env = i := Nat.mod_eq_of_lt raw
  have incSmall := Nat.lt_of_le_of_lt run v.len
  have je : j.eval r.env = i+1 := addOne incSmall index r idx
  have hit := slot_lt h
  have part : Valid (if a.k = 0 then [.narrow index 8 new] else a.packed) r ∧
      a.dest.eval r.env = a.slot i ∧ a.updated.eval r.env = a.replacement i f ∧
      m.store (a.bottom+a.slot i) 1 (a.operand.eval r.env) = some u := by
    by_cases zero : a.k = 0
    · have value : new.eval r.env = i%256 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      simp only [operand,dest,updated,slot,replacement,zero,ite_true,idx,value] at store ⊢
      exact ⟨cons.mpr ⟨by rw [Law.holds,idx,value],empty _⟩,trivial,trivial,
        (truncate_store m _ i).trans store⟩
    · obtain ⟨pack,rowEq,val⟩ := pack_valid ok raw h v (mem := versions m u) (g := g) live rest
      change byteOr.eval r.env = _ at val
      simp only [operand,dest,updated,slot,replacement,ite_eq_right zero,val] at store ⊢
      exact ⟨pack,rowEq,trivial,store⟩
  obtain ⟨laws,addr,value,put⟩ := part
  change Valid _ r
  refine append.mpr ⟨laws,cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨?_,empty _⟩⟩⟩⟩
  · rw [Law.holds,addr,value]; exact ⟨hit,(bounds ok hit).2,rfl⟩
  · rw [Law.holds,addressEq ok addr hit]; exact put
  · rw [Law.holds,idx,E.eval,je,checkedAdd incSmall]

theorem latch_valid {d : Nat} (step : equalityLatch d) {r : Model} {i n : Nat}
    (run : i < n) (size : count.eval r.env = n) (next : j.eval r.env = i+1) :
    Valid [.test (eqz (eq count j)) (decide (i+1 < n)),.test (lt j count) (decide (i+1 < n))] r := by
  have one : d = 1 := of_decide_eq_true step
  have law := unit_latch step run
  rw [one] at law
  refine cons.mpr ⟨?_,cons.mpr ⟨?_,empty _⟩⟩
  · rw [Law.holds,eqz,E.make_eval,eq,E.make_eval,Op.eval,Op.eval,size,next,E.eval,eqz_taken,test_eq]
    by_cases h : i+1 < n
    · rw [decide_eq_true h,decide_eq_false (Ne.symm (law.mpr h))]; rfl
    · have e := Decidable.of_not_not (fun ne => h (law.mp ne))
      rw [decide_eq_false h,decide_eq_true e.symm]; rfl
  · rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,size,next]

def setup (a : Owned) (k : Graph) (q : Point) (v : Args) (m : BIR.Mode) : Setup :=
  ⟨k,q,v.input a k.p,m,a.area,v.inv a k.p⟩

theorem cycle (ok : a.soundShape k) {q : Point} (checked : (a.book k.p k.spec).Checked k q)
    (v : Args) (fits : Fits k.p v.mem) (mode : BIR.Mode) (h : Point) (mem : h ∈ k.points)
    (d : Data) (inv : v.inv a k.p d) :
    Runs k h d mode (setup a k q v mode).cut := by
  obtain ⟨i,m,f,le,hit,run,patch,live,rfl⟩ := inv
  have current := live_patch fits patch
  have idx := Nat.lt_trans run v.len
  intro s₀ i₀ state
  by_cases done : taken (f v.atIx) = true
  · let c : Case := ⟨a.readTest true,.ret watch 0⟩
    apply executeCase (d := v.state a k.p i m f) (m := mode) (checked.cycle h mem) (v.model a i f f (fun _ => m)) c
      (.tail _ (.tail _ (.head _)))
    · intro r
      have laws := read_valid ok hit run (ms := fun _ => m) (g := f) live r
      rw [done] at laws
      exact ⟨rfl,state_eq ok v hit (v.model a i f f (fun _ => m) r) 0 (Nat.mod_eq_of_lt v.len) (Nat.mod_eq_of_lt v.raw)
        (Nat.mod_eq_of_lt idx),fun _ => current,laws⟩
    · intro r s b post
      exact Setup.ret (u := setup a k q v mode) (r := v.model a i f f (fun _ => m) r)
        (v := 0) (x := watch) patch post
    · exact state
  · have inRange := slot_lt (Nat.lt_of_lt_of_le run le)
    have space : a.bottom+a.slot i+1 ≤ m.size := by
      unfold Memory.size
      rw [current.1,Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans inRange ok.2.2.2.1) _)
        ok.2.2.2.2.2.1
    obtain ⟨u,put⟩ := can_store space (a.replacement i f)
    obtain ⟨writes,after⟩ := update live inRange (replacement_raw ..) put
    let g := BIR.storeByte f (a.slot i) (a.replacement i f)
    let model := v.model a i f g (versions m u)
    let more := decide (i+1 < v.n)
    have present : a.turn k.p more ∈ (a.book k.p k.spec).iterations := by
      cases more <;> simp [book]
    have next (r) : j.eval (model r).env = i+1 :=
      addOne (Nat.lt_of_le_of_lt run v.len) index _ (Nat.mod_eq_of_lt idx)
    apply executeCase (d := v.state a k.p i m f) (m := mode) (checked.cycle h mem) model _ present
    · intro r
      have laws := read_valid ok hit run (ms := versions m u) (g := g) live r
      rw [Bool.eq_false_iff.mpr done] at laws
      refine ⟨rfl,state_eq ok v hit (model r) 0 (Nat.mod_eq_of_lt v.len) (Nat.mod_eq_of_lt v.raw)
        (Nat.mod_eq_of_lt idx),versions_live current writes,
        append.mpr ⟨append.mpr ⟨append.mpr ⟨laws,write_valid ok run le live put r⟩,
          latch_valid ok.2.2.2.2.2.2.2.1 run (Nat.mod_eq_of_lt v.len) (next r)⟩,?_⟩⟩
      exact peek_valid ok after (Nat.mod_eq_of_lt v.raw) hit (Nat.mod_eq_of_lt (after _ hit).2)
    · intro r s b post
      by_cases cont : more = true
      · simp only [turn,cont,ite_true] at post
        apply Setup.next _ post
        exact ⟨i+1,u,g,le,hit,of_decide_eq_true cont,patch.trans writes,after,
          state_eq ok v hit _ 1 (Nat.mod_eq_of_lt v.len) (Nat.mod_eq_of_lt v.raw) (next r)⟩
      · simp only [turn,ite_eq_right cont] at post
        exact Setup.ret (patch.trans writes) post
    · exact state

end Oath.Wasm.LLVM.Loops.Owned
