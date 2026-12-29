import Oath.Wasm.Step

/- A cold handler executes ordinary stores before unreachable. Observe
   those stores and the final bytes; a machine trap does not synthesize a
   Blood record. There is no stack-global restoration on the trap edge. -/
namespace Oath.Wasm
set_option backward.match.sparseCases false

def externalCode (kind : Nat) : Option Nat := if kind < 9 then some (kind+1) else none

theorem code_range {kind code : Nat} (ok : externalCode kind = some code) :
    code = kind+1 ∧ 1 ≤ code ∧ code ≤ 9 := by
  unfold externalCode at ok
  split at ok
  · next bound => cases ok; exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _),bound⟩
  · contradiction

structure Record where
  kind : Nat
  origin : Nat
  fnId : Nat

def Record.words (r : Record) : List Nat := [r.kind+1,r.origin,r.fnId,0]

def Record.stores (r : Record) (base : Nat) : List (Nat × Nat) :=
  [(base,r.kind+1),(base+4,r.origin),(base+8,r.fnId),(base+12,0)]

def Memory.record (m : Memory) (base : Nat) : Option (List Nat) := do
  return [← m.load base 4,← m.load (base+4) 4,← m.load (base+8) 4,← m.load (base+12) 4]

def State.trapOK (s : State) (base : Nat) (r : Record) : Bool :=
  (s.store.poisoned && (s.control matches .trapped .unreachable)) &&
  ((externalCode r.kind).isSome && (r.stores base).all s.store.stores.contains) &&
  s.store.memory.any (fun m => decide (m.record base = some r.words))

theorem trap_record {s : State} {base : Nat} {r : Record} (h : s.trapOK base r = true) :
    s.store.poisoned = true ∧ s.control = .trapped .unreachable ∧
    r.kind < 9 ∧ (∀ p ∈ r.stores base, s.store.stores.contains p = true) ∧
    ∃ m, s.store.memory = some m ∧ m.record base = some [r.kind+1,r.origin,r.fnId,0] ∧
      base+16 ≤ m.size := by
  obtain ⟨a,bytes⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨status,writes⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨poisoned,trapped⟩ := Bool.and_eq_true_iff.mp status
  obtain ⟨code,stores⟩ := Bool.and_eq_true_iff.mp writes
  refine ⟨poisoned,?_,?_,List.all_eq_true.mp stores,?_⟩
  · cases e : s.control with
    | trapped why => cases why <;> rw [e] at trapped <;> first | rfl | contradiction
    | _ => rw [e] at trapped; contradiction
  · unfold externalCode at code
    split at code
    · assumption
    · contradiction
  · cases e : s.store.memory with
    | none => rw [e] at bytes; contradiction
    | some m =>
      rw [e] at bytes
      have record : m.record base = some r.words := of_decide_eq_true bytes
      refine ⟨m,rfl,record,?_⟩
      obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp record
      obtain ⟨_,_,b⟩ := Option.bind_eq_some_iff.mp a
      obtain ⟨_,_,c⟩ := Option.bind_eq_some_iff.mp b
      obtain ⟨x,last,_⟩ := Option.bind_eq_some_iff.mp c
      exact Memory.load_bound (m := m) (addr := base+12) (n := 4) (x := x) last

end Oath.Wasm
