import Oath.Wasm.Heap.Guard

namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Values Datum World Instruction execute operand validText)
set_option backward.match.sparseCases false

variable {p : Program} {d : Map} {c : Site} {ls : Locals} {r : Ram} {s : BIR.Generic.State}
  {w : World} {row : Instruction} {x y : Loc} {take : Bool} {dst src : Nat} {xs : Bytes}
  {q : Line}

theorem move_effect (h : Row p c r ls s w row d) (act : row.action = .copy y x take)
    (low : transfer d y x take = some q) : Effect p c r ls s w row q := by
  obtain ⟨t,get,rest⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨⟨_,move⟩,eq⟩ := guarded rest
  cases eq
  obtain ⟨owner,a,hit,held⟩ := h.live.2.2 _ _ get
  cases take with
  | false =>
    refine .next (v := assign s.frame.get y a) ?_ .nil (.refl ..) (h.live.put held ?_ y)
    · simp only [execute,act,hit]; rfl
    · rintro b rfl; cases move rfl
  | true =>
    refine .next (v := assign (erase s.frame.get x) y a) ?_ .nil (.refl ..)
      ((h.live.erase x).put (t := t) held ?_ y)
    · have eq : (s.write y a (some x)).frame.get = assign (erase s.frame.get x) y a := by
        funext z; simp [BIR.Stack.write,BIR.Frame.write,assign,erase]
      simp only [execute,act,hit]
      rw [← eq]; rfl
    · intro b beq; simp [Map.erase,owner _ beq]

theorem constant_effect (h : Row p c r ls s w row d) (act : row.action = .strConst dst xs)
    (ok : validText xs) (bound : d.base+xs.length ≤ heapStart) :
    Effect p c r ls s w row
      (line ((d.extend xs.length).put (.reg dst) (.str d.base xs)) (install d.base xs)) := by
  obtain ⟨u,flow,patch,cells⟩ := static_bytes (r := r) (c := c) (ls := ls)
    (p := d.base) (bs := xs) (Bool.and_eq_true_iff.mp ok).2
    (Nat.le_trans bound (Nat.le_trans (by decide) h.room))
  refine .next (v := assign s.frame.get (.reg dst) (.text xs)) ?_ flow
    (patch.extend h.live.1 (Nat.le_trans bound (by decide))) ?_
  · simp only [execute,act]; rfl
  · exact (h.live.extend bound patch).put (t := .str d.base xs)
      ⟨rfl,ok,h.live.1,Nat.le_refl _,cells⟩ (by nofun) _

theorem row_effect (h : Row p c r ls s w row d) (low : lower d row.action = some q) :
    Effect p c r ls s w row q := by
  cases act : row.action <;> rw [act] at low <;> try contradiction
  case guard => exact guard_effect h act low
  case copy => exact move_effect h act low
  case drop => exact drop_effect h act low
  case literal dst z =>
    obtain ⟨⟨small,_⟩,eq⟩ := guarded low
    cases eq
    exact h.write (x := .lit z) ⟨small,rfl⟩ (by simp only [execute,act])
  case empty =>
    obtain ⟨⟨rfl,free⟩,eq⟩ := guarded low
    cases eq; exact new_effect h act free
  case resize op =>
    cases op with
    | filled =>
      obtain ⟨⟨rfl,free⟩,rest⟩ := guarded low
      obtain ⟨_,len,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,val,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq; exact filled_effect h act free len val
    | push =>
      obtain ⟨rfl,rest⟩ := guarded low
      obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,val,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq; exact push_effect h act get val
    | truncate =>
      obtain ⟨rfl,rest⟩ := guarded low
      obtain ⟨_,get,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,len,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq; exact truncate_effect h act get len
  case bufField dst slot _ _ =>
    obtain ⟨⟨rfl,rfl⟩,rest⟩ := guarded low
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,_,_,_,_,_,hit,buf⟩ := h.live.vec (Map.vector get)
    let ref := Datum.bufferRef slot (.word 8)
    refine .next (v := assign s.frame.get (.reg dst) ref) ?_ .nil (.refl ..) ?_
    · simp [execute,act,buf.view hit]; rfl
    · have m := h.live.erase (.reg dst)
      refine ⟨m.1,m.2.1,?_⟩
      intro x t get
      by_cases eq : x = .reg dst
      · simp [Map.erase,eq] at get
      have a := m.2.2 _ _ get
      simp only [assign,erase,ite_eq_right eq] at a ⊢
      exact a
  case bufLen =>
    obtain ⟨⟨rfl,rfl⟩,rest⟩ := guarded low
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,_,_,_,_,_,hit,buf⟩ := h.live.vec (Map.vector get)
    exact h.write buf.len (by simp [execute,act,buf.view hit])
  case strConst =>
    obtain ⟨⟨ok,room,_⟩,eq⟩ := guarded low
    cases eq; exact constant_effect h act ok room
  case strLen =>
    obtain ⟨_,rest⟩ := guarded low
    obtain ⟨⟨_,xs⟩,get,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨text,_,_⟩ := h.live.str (Map.string get)
    have len := (Bool.and_eq_true_iff.mp (BIR.Generic.text_iff.mp text).2).1
    exact h.write (x := .lit xs.length) ⟨of_decide_eq_true len,rfl⟩ (by simp [execute,act,text])
  case strEq =>
    obtain ⟨_,rest⟩ := guarded low
    obtain ⟨⟨_,a⟩,x,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨_,b⟩,y,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have hx := (h.live.str (Map.string x)).1
    have hy := (h.live.str (Map.string y)).1
    have small : (decide (a = b)).toNat < 2^64 := by cases decide (a = b) <;> decide
    exact h.write (x := .lit (decide (a = b)).toNat) ⟨small,rfl⟩
      (by simp [execute,act,BIR.Generic.sameText,hx,hy])
  case cast dst _ _ x =>
    obtain ⟨⟨rfl,rfl⟩,rest⟩ := guarded low
    obtain ⟨_,rest⟩ := guarded rest
    obtain ⟨_,val,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨z,read,kz⟩ := h.num val
    have op : operand s 8 x = some z := by
      by_cases lt : z < 2^8
      · exact BIR.Generic.operand_iff.mpr ⟨read,lt⟩
      · exact False.elim (h.ok.closed [] (by simp [execute,act,operand,read,guard,lt]; rfl))
    refine h.write kz ?_
    simp only [execute,act,op,unsigned_value (t := ⟨8,false⟩) rfl,BIR.Generic.Integer.encode_nat,
      BIR.Generic.Integer.modulus,Nat.mod_eq_of_lt kz.1]
  case binary =>
    obtain ⟨_,rest⟩ := guarded low
    obtain ⟨_,x,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,y,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z,plain,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨small,eq⟩ := guarded rest
    cases eq
    exact h.write (x := .lit z) ⟨small,rfl⟩ (by simp [execute,act,h.lit x,h.lit y,plain])
  case jump =>
    cases low; exact .next (by simp only [execute,act]; rfl) .nil (.refl ..) h.live
  case branch =>
    obtain ⟨z,get,rest⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨test,eq⟩ := guarded rest
    cases eq
    refine .next ?_ .nil (.refl ..) h.live
    rcases test with rfl|rfl <;> simp [execute,act,h.lit get] <;> rfl
  case ret =>
    obtain ⟨_,rest⟩ := guarded low
    obtain ⟨_,val,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,hit,kz⟩ := h.live.num (Map.number val)
    exact .ret (by simp [execute,act,hit,h.root]) kz.read kz.1

end Oath.Wasm.Structural.Heap
