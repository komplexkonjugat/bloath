import Oath.Wasm.Linear.Effect

namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Bounds)
open Oath.BIR.Generic (Shape View Datum World Instruction operand execute finish accessResult
  operand_iff indexCase)
set_option backward.match.sparseCases false

structure Located (c : Site) (r : Ram) (ls : Locals) (sh : Shape) (v : BIR.Generic.View) (a : Access) : Prop where
  len : v.size < 2^64
  count : ∀ {xs}, Flow c r ls xs [(a.len,types xs)] r ls (raw v.size::xs)
  data : ∀ i, i < v.size → v.read i < 2^sh.width ∧ v.read i < 2^64 ∧
    ∀ j, Has c ls j i → Flow c r ls [] (address a.base j a.lane ++
      [(loadOp a.lane a.offset,[.i32])]) r ls [raw (v.read i)]

variable {g : Image} {l : Layout} {c : Site} {ls : Locals} {r : Ram}
  {s t : BIR.Generic.State} {w : World} {row : Instruction} {a : Access} {v : BIR.Generic.View}
  {sh : Shape} {slot dst ix src i n j : Nat} {mode : Bounds} {k : Lane} {body : Seq}

theorem Row.operand {bits : Nat} (h : Row g l c r ls s w row) (src : operand s bits ix = some i) :
    i < 2^bits ∧ Has c ls ((g.plan l).addr l (.reg ix)) i := by
  obtain ⟨hit,lt⟩ := operand_iff.mp src
  obtain ⟨datum,read,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases datum <;> cases eq
  exact ⟨lt,(h.live.word read).2⟩

theorem Row.ownedSize (h : Row g l c r ls s w row)
    (ty : (g.plan l).kind l (.slot slot) = .owned k n) : n < 2^64 := by
  have lt := h.window.small (l := l) (.slot slot)
  rw [ty] at lt
  exact widen32 (Nat.le_trans (Nat.le_mul_of_pos_left n k.positive) (Nat.le_of_lt lt))

theorem access_lt {z off : Nat} (bound : z+off+k.bytes ≤ r.mem.size) : z < 2^32 :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right z off) (Nat.lt_add_of_pos_right k.positive))
    (Nat.le_trans bound (mem_cap _))

theorem Row.locate (h : Row g l c r ls s w row)
    (access : selectAccess (g.plan l) l slot sh = some a)
    (view : BIR.Generic.view s w.memory slot (some sh) = some v) : Located c r ls sh v a := by
  cases hit : s.frame.get (.slot slot) with
  | none => simp [BIR.Generic.view,hit] at view
  | some datum =>
    have data := (h.live _ _ hit).2
    delta selectAccess at access
    cases ty : (g.plan l).kind l (.slot slot) <;> rw [ty] at access data <;> try contradiction
    case owned k n =>
      obtain ⟨rfl,eq⟩ := guarded access
      cases eq
      cases data with
      | @owned _ _ f cells =>
        have lt := h.ownedSize ty
        cases Option.some.inj (view.symm.trans (BIR.Generic.owned_view hit lt w.memory))
        refine ⟨lt,.lit lt,?_⟩
        intro i hi
        obtain ⟨load,small⟩ := cells i hi
        refine ⟨small,Lane.word small,?_⟩
        intro j read
        rw [Nat.add_right_comm] at load
        exact (Flow.index (base := none) (k := k) rfl read
          (access_lt (Memory.load_bound load))).seq (.load load)
    case view extent =>
      obtain ⟨rfl,eq⟩ := guarded access
      cases eq
      cases data with
      | @view _ base vs _ eq _ ok len addr size cells =>
        cases eq
        have lt := Nat.lt_of_le_of_lt (Linear.extent ok).2.1 (by decide : 536870911 < 2^64)
        have length : extent = none ∨ extent = some vs.length := by
          cases extent with
          | none => exact .inl rfl
          | some n => exact .inr (congrArg some (Nat.eq_of_beq_eq_true len))
        cases Option.some.inj (view.symm.trans (BIR.Generic.slice_view hit length lt w.memory))
        refine ⟨lt,.get size.1 size.2,?_⟩
        intro i hi
        obtain ⟨load,small⟩ := cells i hi
        refine ⟨small,Lane.word small,?_⟩
        intro j read
        have lim := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 4))
          (mapped_index ok hi).2.2
        exact (Flow.index (base := some _) (a := base) (k := .full) addr read lim).seq
          (.load (off := 0) load)

theorem length_effect (h : Row g l c r ls s w row)
    (act : row.action = .length dst slot (some sh)) (scalar : Scalar (g.plan l) l (.reg dst))
    (access : selectAccess (g.plan l) l slot sh = some a) :
    Effect g l c r ls s w row (.next [(a.len,[]),(.localSet ((g.plan l).addr l (.reg dst)),[.i64])]) := by
  cases view : BIR.Generic.view s w.memory slot (some sh) with
  | none => exact False.elim (h.ok.supported (by simp only [execute,act,view]))
  | some v =>
    have atView := h.locate access view
    exact h.done (t := BIR.Generic.write s dst v.size) (by simp only [execute,act,view])
      (h.word scalar atView.len (atView.count (xs := [])))

-- An indexMax annotation may stop the BIR with a proof gap. Erasing
-- that test is justified only on a defined execution, exactly as for
-- Proved. A live bounds test still runs on the indexMax path.
theorem bounds_effect (h : Row g l c r ls s w row)
    (step : execute g.p.code w.mode s w.memory row = accessResult s w.memory row.origin n i mode t)
    (small : i < 2^64) (lt : n < 2^64) (ix : Has c ls j i)
    (len : Flow c r ls [raw i] [(a.len,[.i64])] r ls [raw n,raw i])
    (ok : i < n → Performs g l c r ls s w row.origin (.next body) (.run t,w)) :
    Effect g l c r ls s w row (a.bounds mode j body) := by
  have cmp : Flow c r ls [] [(.localGet j,[]),(a.len,[.i64]),(.numeric 0x5a,[.i64,.i64])]
      r ls [flag (decide (i ≥ n)).toNat] := by
    refine ((Flow.get ix.1 ix.2).seq len).seq (.two (z := (decide (i ≥ n)).toNat) rfl ?_)
    rw [raw_bits small,raw_bits lt]; rfl
  unfold accessResult indexCase at step
  split at step
  · split at step
    · next hit =>
      apply h.done step
      unfold Access.bounds
      split
      · exact ok hit
      · rw [decide_eq_false (Nat.not_le_of_lt hit)] at cmp
        exact .pass cmp (ok hit)
    · next miss =>
      split at step
      · exact False.elim (h.ok.proved step)
      · next ne =>
        rw [Access.bounds,ite_eq_right ne]
        rw [decide_eq_true (Nat.le_of_not_lt miss)] at cmp
        apply h.scalar (δ := .trap 3) (.stop cmp)
        exact step
  · exact False.elim (h.ok.proved step)

theorem load_effect (h : Row g l c r ls s w row)
    (act : row.action = .guard (.load dst slot ix sh) mode) (scalar : Scalar (g.plan l) l (.reg dst))
    (access : selectAccess (g.plan l) l slot sh = some a) :
    Effect g l c r ls s w row (a.read mode ((g.plan l).addr l (.reg ix)) ((g.plan l).addr l (.reg dst))) := by
  have run : execute g.p.code w.mode s w.memory row =
      BIR.Generic.checked s w.memory row.origin (.load dst slot ix sh) mode := by simp only [execute,act]
  have valid : (BIR.Generic.Check.load dst slot ix sh).eval s w.memory ≠ none := by
    intro bad
    cases mode <;> simp only [BIR.Generic.checked,BIR.Generic.checked.resolve,bad] at run
    · exact h.ok.supported run
    · exact h.ok.supported run
    · repeat' first | exact h.ok.proved run | exact h.ok.supported run | split at run
  cases view : BIR.Generic.view s w.memory slot (some sh) with
  | none => exact False.elim (valid (by simp [BIR.Generic.Check.eval,view]))
  | some v =>
    cases index : operand s 64 ix with
    | none => exact False.elim (valid (by simp [BIR.Generic.Check.eval,view,index]))
    | some i =>
      have atView := h.locate access view
      obtain ⟨small,get⟩ := h.operand index
      have step := BIR.Generic.load_step view index (fun lt => (atView.data _ lt).1) dst row.origin mode
      refine bounds_effect h (run.trans step) small atView.len get atView.count ?_
      intro lt
      obtain ⟨_,cap,load⟩ := atView.data i lt
      have result := h.word (kill := none) scalar cap (load _ get)
      rw [List.append_assoc] at result
      exact result

theorem store_effect (h : Row g l c r ls s w row)
    (act : row.action = .guard (.store slot ix src ⟨k.bits,.owned n⟩) mode)
    (ty : (g.plan l).kind l (.slot slot) = .owned k n) :
    Effect g l c r ls s w row ((ownedAccess (g.plan l) l slot k n).write mode
      ((g.plan l).addr l (.reg ix)) ((g.plan l).addr l (.reg src))) := by
  let check := BIR.Generic.Check.store slot ix src ⟨k.bits,.owned n⟩
  have run : execute g.p.code w.mode s w.memory row =
      BIR.Generic.checked s w.memory row.origin check mode := by simp only [execute,act,check]
  have valid : check.eval s w.memory ≠ none := by
    intro bad
    cases mode <;> simp only [BIR.Generic.checked,BIR.Generic.checked.resolve,bad] at run
    · exact h.ok.supported run
    · exact h.ok.supported run
    · repeat' first | exact h.ok.proved run | exact h.ok.supported run | split at run
  cases hit : s.frame.get (.slot slot) with
  | none => exact False.elim (valid (by simp [check,BIR.Generic.Check.eval,BIR.Generic.view,hit]))
  | some datum =>
    obtain ⟨has,data⟩ := h.live _ _ hit
    rw [ty] at data
    cases data with
    | @owned _ _ f cells =>
      have size := h.ownedSize ty
      have view := BIR.Generic.owned_view hit size w.memory
      cases index : operand s 64 ix with
      | none => exact False.elim (valid (by simp [check,BIR.Generic.Check.eval,view,index,BIR.Generic.arrayView]))
      | some i =>
        cases value : operand s k.bits src with
        | none =>
          exact False.elim (valid (by simp [check,BIR.Generic.Check.eval,view,index,value,BIR.Generic.arrayView]))
        | some z =>
          obtain ⟨small,get⟩ := h.operand index
          obtain ⟨cap,word⟩ := h.operand value
          have step := (BIR.Generic.store_step hit size index value w.memory row.origin mode).2
          refine bounds_effect h (run.trans step) small size get (.lit size) ?_
          intro lt
          let off := (g.plan l).offset l (.slot slot)
          have bound := Memory.load_bound (cells i lt).1
          obtain ⟨u,stored⟩ := can_store bound z
          have localStore : r.mem.store (r.sp+k.bytes*i+off) k.bytes z = some u := by
            rw [Nat.add_right_comm]; exact stored
          have lim := access_lt (Memory.replace_bound localStore).1
          refine h.object has ((Flow.index (base := none) (k := k) rfl get lim).seq
            ((Flow.get word.1 word.2).seq (Flow.store (Lane.word cap) localStore))) ?_ ?_
          · rw [ty]
            refine (replaced stored).extend (Nat.le_add_right ..) ?_
            rw [Nat.add_assoc (r.sp+_)]
            exact Nat.add_le_add_left (cell_end _ lt) _
          · rw [ty]; exact .owned (cells.set cap stored)

end Oath.Wasm.Structural.Linear
