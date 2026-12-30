import Oath.X64.LLVM.Loops.Rows

namespace Oath.X64.LLVM.Loops
open Oath.BIR (Loc Mode Bounds storeByte)
open Oath.BIR.Generic
set_option backward.match.sparseCases false
variable {p : Code} {id : Nat} {s : Store} {ρ : Inputs} {mode : Mode}
  {h init : Heap} {u : Values} {i : Instruction} {c : Cursor}

theorem checked_tick (act : i.action = .guard op b) (tag : b = .checked ∨ b = .proved)
    (ok : op.eval (state id s u) .empty = some (.ok (t,Memory.empty))) :
    execute p mode (state id s u) .empty i = .tick (.run t) .empty := by
  rw [execute,act]
  rcases tag with rfl|rfl <;> simp only [BIR.Generic.checked,BIR.Generic.checked.resolve,ok]

def arithmetic (c : Cursor) (d : Nat) (t : Integer) (k : Arithmetic) (x y : Nat) (b : Bounds) :
    Option (Rows c (.guard (.arithmetic d t k x y) b)) := do
  match hx : c.store.read t.bits x,hy : c.store.read t.bits y with
  | some a,some v =>
    match eq : Source.arith t k a v with
    | none => none
    | some z =>
      let out := c.store.write (.reg d) (norm z.result)
      if ok : ¬c.store.live (.reg d) ∧ (b = .checked ∨ (b = .proved ∧ select c.facts z.bad = some false)) then
        return ⟨paths c z.bad (.stop (.fault 0)) (.run out),by
          intro p id mode ρ init h u i hit act env tr r
          obtain ⟨xv,xs,_⟩ := r.read hx id
          obtain ⟨yv,ys,_⟩ := r.read hy id
          have small : a.eval ρ < t.modulus ∧ v.eval ρ < t.modulus := ⟨xs,ys⟩
          have result := Source.arith_ok eq xs ys
          by_cases bad : z.bad.eval ρ = 1
          · obtain ⟨mem,fs⟩ := taken env z.bad (.stop (.fault 0)) (.run out) (decide_eq_true bad)
            have tag : b = .checked := by
              rcases ok.2 with good|good
              · exact good
              · exact False.elim (of_decide_eq_false (selected good.2 env) bad)
            have step : execute p mode (state id c.store u) .empty i =
                finish (state id c.store u) .empty (.trap 0 i.origin) := by
              rw [execute,act,tag]
              simp only [BIR.Generic.checked,BIR.Generic.checked.resolve,Check.eval,xv,yv,guard,ite_eq_left small,bind,
                Option.bind,pure,result,ite_eq_left bad]
              rfl
            exact ⟨_,mem,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,tick hit step,h,fs,tr,
              show (0:Nat) = 0 ∧ (mode = .frozen ∨ (0:Nat) ≠ 4) from ⟨rfl,.inr (by decide)⟩⟩
          · obtain ⟨mem,fs⟩ := taken env z.bad (.stop (.fault 0)) (.run out) (decide_eq_false bad)
            let dst := put u (.reg d) (.word ((norm z.result).eval ρ))
            have step : execute p mode (state id c.store u) .empty i =
                .tick (.run (state id out dst)) .empty := by
              apply checked_tick act (ok.2.imp_right And.left)
              simp only [Check.eval,xv,yv,guard,ite_eq_left small,bind,Option.bind,pure,result,
                ite_eq_right bad,dst,norm_eval]
              rfl
            exact ⟨_,mem,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,tick hit step,h,fs,tr,dst,rfl,
              r.write _ ok.1 (fun _ _ => by contradiction)⟩⟩
      else none
  | _,_ => none

def fill (c : Cursor) (d n x w : Nat) : Option (Rows c (.fill d n x w)) :=
  match hx : c.store.read 8 x with
  | none => none
  | some a =>
    if ok : w = 8 ∧ n < 2^64 ∧ c.store.area = .empty then
      let out := c.store.bulk (.reg d) (.array n)
      some ⟨[{c.row (.run out) with events := c.events++[.fill n a]}],by
        intro p id mode ρ init h u i hit act env tr r
        obtain ⟨_,small,get⟩ := r.read hx id
        have prior := r.reg
        rw [ok.2.2] at prior
        cases prior
        let t := Heap.array n (fun _ => a.eval ρ)
        let dst := put u (.reg d) t.datum
        have step : execute p mode (state id c.store u) .empty i =
            .tick (.run (state id out dst)) .empty := by
          rw [execute,act,ok.1]
          simp only [initializer,guard,ite_eq_left ok.2.1,bind,Option.bind,get]; rfl
        exact ⟨_,List.mem_cons_self,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,tick hit step,t,env,
          tr.append (.fill ok.2.1 small),dst,rfl,r.bulk (.array ok.2.1 (fun _ _ => small)) _⟩⟩
    else none

theorem Models.view (r : Models ρ h u s) (live : s.live (.slot slot)) (id : Nat) :
    ∃ put, BIR.Generic.view (state id s u) .empty slot (some s.area.shape) =
      some ⟨s.area.size.eval ρ,h.read,put⟩ := by
  obtain ⟨ne,loc⟩ := live
  have hit := r.mem ne
  rw [loc] at hit
  have reg := r.reg
  generalize s.area = a at ne reg ⊢
  cases reg with
  | empty => contradiction
  | @array n data lt _ =>
    refine ⟨some (fun j v => ((state id s u).write (.slot slot) (.owned 8 n (storeByte data j v)),
      Memory.empty)),?_⟩
    simp only [BIR.Generic.view,state,hit,Heap.datum,bind,Option.bind,Area.shape,lt,guard,and_self,ite_true]
    rfl
  | slice _ len lt _ =>
    refine ⟨none,?_⟩
    simp only [BIR.Generic.view,state,hit,Heap.datum,bind,Option.bind,Area.shape,Area.size,len,lt,
      guard,true_or,and_self,ite_true]
    rfl

def lengthRow (c : Cursor) (d slot : Nat) (a : Option Shape) :
    Option (Rows c (.length d slot a)) :=
  if ok : c.store.live (.slot slot) ∧ a = some c.store.area.shape ∧ ¬c.store.live (.reg d) then
    some (simple c _ (c.store.write (.reg d) c.store.area.size) (by
      intro p id mode ρ h u i act r
      obtain ⟨_,get⟩ := r.view ok.1 id
      refine ⟨_,?_,r.write _ ok.2.2 (fun _ _ => by contradiction)⟩
      rw [execute,act,ok.2.1]; simp only [get]; rfl))
  else none

theorem Region.small {i : Nat} (r : Region ρ a h) (lt : i < a.size.eval ρ) : h.read i < 2^a.width := by
  cases r with
  | empty => exact False.elim (Nat.not_lt_zero _ lt)
  | array _ ok => exact ok _ lt
  | slice _ len _ ok => rw [Area.size,len] at lt; exact ok _ lt

def load (c : Cursor) (d slot x : Nat) (a : Shape) (b : Bounds) :
    Option (Rows c (.guard (.load d slot x a) b)) :=
  match hx : c.store.read 64 x with
  | none => none
  | some i =>
    if ok : c.store.live (.slot slot) ∧ a = c.store.area.shape ∧ ¬c.store.live (.reg d) ∧
        (b = .checked ∨ b = .proved) ∧ c.store.freeAt c.fresh ∧
        c.events.all (Event.freeAt c.fresh) ∧ c.facts.all (Fact.freeAt c.fresh) ∧ free c.fresh i then
      match below c.facts i c.store.area.size with
      | .no => none
      | .yes bound =>
        let z := Expr.arg c.fresh c.store.area.width
        let out := c.store.write (.reg d) z
        some ⟨[⟨c.facts,c.events++[.read c.store.area i z],c.fresh+1,.run out⟩],by
          intro p id mode ρ init h u ins hit act env tr r
          obtain ⟨live,shape,dst,tag,fr,fe,ff,fi⟩ := ok
          obtain ⟨_,_,get⟩ := r.read hx id
          obtain ⟨_,access⟩ := r.view live id
          have lt := bound ρ env
          have small := r.reg.small lt
          let v := h.read (i.eval ρ)
          let σ := {ρ with word := fun k => if k = c.fresh then v else ρ.word k}
          have same : Same c.fresh ρ σ := ⟨rfl,fun k less => (ite_eq_right (Nat.ne_of_lt less)).symm⟩
          have value : z.eval σ = v := by simp only [z,Expr.eval,σ,ite_true]; exact Nat.mod_eq_of_lt small
          have width : c.store.area.shape.width = c.store.area.width := by cases c.store.area <;> rfl
          have step : execute p mode (state id c.store u) .empty ins =
              .tick (.run (state id out (put u (.reg d) (.word v)))) .empty := by
            apply checked_tick act tag
            simp only [Check.eval,shape,access,get,bind,Option.bind,readAt,ite_eq_left lt,width,
              guard,ite_eq_left small]; rfl
          have written := (r.fresh fr same).write z dst (kill := none) (fun _ _ => by contradiction)
          rw [value] at written
          have reg := (r.fresh fr same).reg
          refine ⟨_,List.mem_cons_self,σ,_,same,Nat.le_succ _,tick hit step,h,same.facts ff env,
            (same.trace fe tr).append (.read reg ?_ ?_),_,rfl,written⟩
          · exact bound σ (same.facts ff env)
          · rw [value,← same.expr fi]⟩
    else none

def store (c : Cursor) (slot x y : Nat) (a : Shape) (b : Bounds) :
    Option (Rows c (.guard (.store slot x y a) b)) :=
  match ha : c.store.area,hx : c.store.read 64 x,hy : c.store.read 8 y with
  | .array n,some i,some v =>
    if ok : c.store.loc = .slot slot ∧ a = ⟨8,.owned n⟩ ∧ (b = .checked ∨ b = .proved) then
      match limit c.facts i n with
      | .no => none
      | .yes bound =>
        let out := c.store.bulk (.slot slot) (.array n)
        some ⟨[{c.row (.run out) with events := c.events++[.write n i v]}],by
          intro p id mode ρ init h u ins hit act env tr r
          obtain ⟨_,_,get⟩ := r.read hx id
          obtain ⟨_,small,val⟩ := r.read hy id
          have reg := r.reg
          rw [ha] at reg
          cases reg with
          | @array _ data size all =>
            have lt := bound ρ env
            have mem := r.mem (by rw [ha]; intro he; cases he)
            rw [ok.1] at mem
            let t := Heap.array n (storeByte data (i.eval ρ) (v.eval ρ))
            have newReg : Region ρ (.array n) t := by
              refine .array size ?_
              intro j hj
              by_cases eq : j = i.eval ρ
              · rw [eq,BIR.load_store_same]; exact small
              · rw [BIR.load_store_other _ _ _ _ eq]; exact all _ hj
            have step : execute p mode (state id c.store u) .empty ins =
                .tick (.run (state id out (put u (.slot slot) t.datum))) .empty := by
              apply checked_tick act ok.2.2
              have read : (state id c.store u).frame.get (.slot slot) = _ := mem
              simp only [Check.eval,BIR.Generic.view,read,Heap.datum,ok.2.1,guard,size,and_self,
                ite_true,bind,Option.bind,pure,get,val,ite_eq_left lt]; rfl
            exact ⟨_,List.mem_cons_self,ρ,_,⟨rfl,fun _ _ => rfl⟩,Nat.le_refl _,tick hit step,t,env,
              tr.append (.write lt small),_,rfl,r.bulk newReg _⟩⟩
    else none
  | _,_,_ => none

def row (c : Cursor) : (a : Action) → Option (Rows c a)
  | .literal d v => literal c d v
  | .copy d x take => copy c d x take
  | .binary d t k x y => binary c d t k x y
  | .cast d t z x => castRow c d t z x
  | .guard (.arithmetic d t k x y) b => arithmetic c d t k x y b
  | .guard (.load d s x a) b => load c d s x a b
  | .guard (.store s x y a) b => store c s x y a b
  | .fill d n x w => fill c d n x w
  | .length d s a => lengthRow c d s a
  | .branch x y n => branch c x y n
  | .jump j => some (simple c _ (c.store.goto j) (by
      intro p id mode ρ h u i act r
      exact ⟨u,by rw [execute,act]; rfl,r.goto _⟩))
  | .ret x => ret c x
  | .trap k => if k < 15 then some (trap c k) else none
  | _ => none

end Oath.X64.LLVM.Loops
