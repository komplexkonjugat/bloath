import Oath.Wasm.Linear.Index

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Datum sliceWord Instruction World execute gather)
set_option backward.match.sparseCases false

inductive Sources (c : Site) (ls : Locals) (k : Lane) : List Nat → List Nat → Prop where
  | nil : Sources c ls k [] []
  | cons : Has c ls i v → v < 2^k.bits → Sources c ls k is vs →
      Sources c ls k (i::is) (v::vs)

variable {g : Image} {l : Layout} {c : Site} {ls : Locals} {r : Ram} {k : Lane}
  {s : BIR.Generic.State} {w : World} {row : Instruction} {is vs xs : List Nat}
  {off dst n z i width : Nat} {m u : Memory}

theorem head_tail {a : Nat} (head : m.load a k.bytes = some z) (lt : z < 2^k.bits)
    (tail : Cells m (a+k.bytes) k vs.length (sliceWord vs)) :
    Cells m a k (z::vs).length (sliceWord (z::vs)) := by
  intro j hj
  cases j with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact ⟨head,lt⟩
  | succ j =>
    rw [Nat.mul_succ,Nat.mul_comm k.bytes j,Nat.add_comm (j*_),
      ← Nat.add_assoc,Nat.mul_comm j]
    exact tail j (Nat.lt_of_succ_lt_succ hj)

theorem prepend {a : Nat} (store : m.store a k.bytes z = some u) (small : z < 2^k.bits)
    {v : Memory} (patch : Patch u v (a+k.bytes) (k.bytes*vs.length))
    (tail : Cells v (a+k.bytes) k vs.length (sliceWord vs)) :
    Patch m v a (k.bytes*(vs.length+1)) ∧ Cells v a k (z::vs).length (sliceWord (z::vs)) := by
  have hit := stored store (by rw [Lane.bits,Nat.pow_mul] at small; exact small)
  refine ⟨?_,head_tail (patch.load hit (.inl (Nat.le_refl _))) small tail⟩
  rw [Nat.mul_succ,Nat.add_comm (k.bytes*_)]
  exact ((replaced store).extend (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_add_right ..) _)).trans
    (patch.extend (Nat.le_add_right ..) (Nat.le_of_eq (Nat.add_assoc ..)))

theorem Sources.save (src : Sources c ls k is vs)
    (room : r.sp+off+k.bytes*vs.length ≤ r.mem.size) :
    ∃ u, Flow c r ls [] (saveList off k is) {r with mem := u} ls [] ∧
      Patch r.mem u (r.sp+off) (k.bytes*vs.length) ∧
      Cells u (r.sp+off) k vs.length (sliceWord vs) := by
  induction src generalizing off r with
  | nil => exact ⟨r.mem,.nil,.refl ..,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | @cons i z is vs value lt _ ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (k.bytes*_),
      ← Nat.add_assoc] at room
    obtain ⟨u,store⟩ := can_store (Nat.le_trans (Nat.le_add_right ..) room) z
    obtain ⟨v,flow,patch,tail⟩ := ih (r := {r with mem := u}) (off := off+k.bytes)
      (by change r.sp+_+_ ≤ u.size; unfold Memory.size; rw [(replaced store).pages,← Nat.add_assoc]; exact room)
    change Patch u v (r.sp+_) _ at patch
    rw [← Nat.add_assoc] at patch
    change Cells v (r.sp+_) _ _ _ at tail
    rw [← Nat.add_assoc] at tail
    exact ⟨v,(Flow.saveWord value (Lane.word lt) store).seq flow,prepend store lt patch tail⟩

theorem Sources.repeat (val : Has c ls i z) (lt : z < 2^k.bits) (n : Nat) :
    Sources c ls k (List.replicate n i) (List.replicate n z) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ,List.replicate_succ]; exact .cons val lt ih

theorem same_word (lt : i < n) (z : Nat) : sliceWord (List.replicate n z) i = z := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem fill_bytes (val : Has c ls i z) (lt : z < 256) (small : n < 2^32) (pos : 0 < n)
    (room : r.sp+off+n ≤ r.mem.size) :
    ∃ u, Flow c r ls [] (pointer off ++ [(.localGet i,[.i32]),(.numeric 0xa7,[.i64,.i32]),
      (.int32 n,[.i32,.i32]),(.memoryFill,[.i32,.i32,.i32])]) {r with mem := u} ls [] ∧
      Patch r.mem u (r.sp+off) n ∧ Cells u (r.sp+off) .byte n (fun _ => z) := by
  have addr := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (Nat.le_trans room (mem_cap _))
  have value : z < 2^32 := Nat.lt_trans lt (by decide)
  have existsMem : ∃ u, r.mem.fill (r.sp+off) z n = some u := by
    unfold Memory.fill Memory.replace; rw [ite_eq_left room]; exact ⟨_,rfl⟩
  obtain ⟨u,fill⟩ := existsMem
  have patch := replaced fill
  refine ⟨u,(Flow.ptr addr).seq ((Flow.get val.1 val.2).seq
    ((Flow.wrap (widen32 (Nat.le_of_lt value))).seq ((Flow.const32 small).seq ?_))),patch,?_⟩
  · refine Flow.one (fun e => e.memory patch.pages patch.limit) ?_
    intro fs rest _
    let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [flag n,flag z,flag (r.sp+off)],fs⟩
    change cur.commit ⟨[.i32,.i32,.i32],[]⟩
      (r.mem.fill (flag (r.sp+off)).bits (flag z).bits (flag n).bits) = _
    rw [flag_bits addr,flag_bits value,flag_bits small,fill]; rfl
  · intro j hj
    change u.load (r.sp+off+1*j) 1 = some z ∧ _
    rw [Nat.one_mul]
    refine ⟨loaded ?_ ?_ lt,lt⟩
    · unfold Memory.size; rw [patch.pages,Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left hj _) room
    · intro p
      have zero : p.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.isLt)
      rw [zero,Nat.add_zero,Nat.pow_zero,Nat.div_one]
      exact Memory.replace_inside fill ⟨j,hj⟩

theorem initialize_array (val : Has c ls i z) (lt : z < 2^k.bits) (small : k.bytes*n < 2^32)
    (room : r.sp+off+k.bytes*n ≤ r.mem.size) :
    ∃ u, Flow c r ls [] (fillOps off i k n) {r with mem := u} ls [] ∧
      Patch r.mem u (r.sp+off) (k.bytes*n) ∧ Cells u (r.sp+off) k n (fun _ => z) := by
  unfold fillOps
  split
  · next eq =>
    subst k
    split
    · next eq => subst n; exact ⟨r.mem,.nil,.refl ..,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    · next ne =>
      simp only [Lane.bytes,Nat.one_mul] at small room ⊢
      exact fill_bytes val lt small (Nat.pos_of_ne_zero ne) room
  · obtain ⟨u,flow,patch,data⟩ := (Sources.repeat val lt n).save
      (r := r) (off := off) (by rw [List.length_replicate]; exact room)
    rw [List.length_replicate] at patch data
    refine ⟨u,flow,patch,?_⟩
    intro j hj
    have cell := data j hj
    rw [same_word hj] at cell; exact cell

theorem array_checked (ok : checkArray (g.plan l) l dst width n = some k) :
    l.has (.reg dst) ∧ (g.plan l).kind l (.reg dst) = .owned k n ∧ k.bits = width := by
  delta checkArray at ok
  cases h : (g.plan l).kind l (.reg dst) <;> rw [h] at ok <;> try contradiction
  obtain ⟨check,eq⟩ := guarded ok
  obtain ⟨mem,test⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨a,b⟩ := of_decide_eq_true test
  cases eq; cases b; exact ⟨mem,rfl,a⟩

theorem fill_effect (h : Row g l c r ls s w row) (act : row.action = .fill dst n i width)
    (test : checkArray (g.plan l) l dst width n = some k) :
    Effect g l c r ls s w row (.next (fillOps ((g.plan l).offset l (.reg dst))
      ((g.plan l).addr l (.reg i)) k n)) := by
  obtain ⟨mem,ty,rfl⟩ := array_checked test
  cases value : BIR.Generic.initializer s k.bits n i with
  | none => exact False.elim (h.ok.supported (by simp only [execute,act,value]))
  | some z =>
    obtain ⟨lt,val⟩ := h.operand (guarded value).2
    have cap := h.window.small (l := l) (.reg dst)
    have room := h.window.bound (l := l) (.reg dst)
    rw [ty] at cap room
    obtain ⟨u,flow,patch,data⟩ := initialize_array (k := k) (n := n) val lt cap room
    refine h.done (t := s.write (.reg dst) (.owned k.bits n (fun _ => z)))
      (by simp only [execute,act,value]) (h.object mem flow ?_ ?_)
    · rw [ty]; exact patch
    · rw [ty]; exact .owned data

theorem gather_words {ds : List Datum} (h : Row g l c r ls s w row)
    (args : gather s xs = some ds) (all : xs.all fun j => Scalar (g.plan l) l (.reg j)) :
    ∃ vs, ds = vs.map Datum.word ∧ Sources c ls .wide (regList (g.plan l) l xs) vs := by
  induction xs generalizing ds with
  | nil => cases args; exact ⟨[],rfl,.nil⟩
  | cons j xs ih =>
    rw [gather,List.mapM_cons] at args
    obtain ⟨datum,read,next⟩ := Option.bind_eq_some_iff.mp args
    obtain ⟨ds,more,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨a,rfl,small,val⟩ := h.live.scalar read (of_decide_eq_true (Bool.and_eq_true_iff.mp first).2)
    obtain ⟨vs,rfl,src⟩ := ih more rest
    exact ⟨a::vs,rfl,.cons val small src⟩

theorem array_words {ds : List Datum} (h : Row g l c r ls s w row)
    (args : gather s xs = some ds) (words : ds.mapM Datum.asWord = some vs)
    (lt : vs.all (· < 2^k.bits)) :
    vs.length = xs.length ∧ Sources c ls k (regList (g.plan l) l xs) vs := by
  induction xs generalizing ds vs with
  | nil => cases args; cases words; exact ⟨rfl,.nil⟩
  | cons j xs ih =>
    rw [gather,List.mapM_cons] at args
    obtain ⟨datum,read,next⟩ := Option.bind_eq_some_iff.mp args
    obtain ⟨ds,more,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    rw [List.mapM_cons] at words
    obtain ⟨a,val,next⟩ := Option.bind_eq_some_iff.mp words
    obtain ⟨vs,tail,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp lt
    obtain ⟨len,src⟩ := ih more tail rest
    cases datum <;> cases val
    exact ⟨congrArg Nat.succ len,.cons (h.live.word read).2 (of_decide_eq_true first) src⟩

theorem array_effect (h : Row g l c r ls s w row) (act : row.action = .array dst (some width) xs)
    (test : checkArray (g.plan l) l dst width xs.length = some k) :
    Effect g l c r ls s w row (.next (saveList ((g.plan l).offset l (.reg dst)) k
      (regList (g.plan l) l xs))) := by
  obtain ⟨mem,ty,rfl⟩ := array_checked test
  cases value : BIR.Generic.arrayArgs s (some k.bits) xs with
  | none => exact False.elim (h.ok.supported (by simp only [execute,act,value]))
  | some a =>
    obtain ⟨ds,args,data⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨vs,words,rest⟩ := Option.bind_eq_some_iff.mp data
    obtain ⟨test,eq⟩ := guarded rest
    cases eq
    obtain ⟨len,src⟩ := array_words (k := k) h args words test
    rw [← len] at ty
    have room := h.window.bound (l := l) (.reg dst)
    rw [ty] at room
    obtain ⟨u,flow,patch,cells⟩ := src.save (r := r) room
    refine h.done (t := s.write (.reg dst) (.owned k.bits vs.length (sliceWord vs)))
      (by simp only [execute,act,value]) (h.object mem flow ?_ ?_)
    · rw [ty]; exact patch
    · rw [ty]; exact .owned cells

end Oath.Wasm.Structural.Linear
