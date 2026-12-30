import Oath.Wasm.LLVM.Execute

namespace Oath.Wasm.LLVM.W
set_option backward.match.sparseCases false

def select (s : W) : Build (s.Rule (.select none)) :=
  match eq : s.frame.stack with
  | ⟨.i32,x⟩::b::a::xs =>
    if h : a.ty = b.ty ∧ isRef a.ty = false ∧ x.hi < 2^32 then
      some ⟨.split x (s.stack (a::xs)) (s.stack (b::xs)),by
        intro ρ
        rw [Edge.split_plan]
        let k := (s.stack xs).cursor ρ
        have same : s.cursor ρ = k.stack (word .i32 (x.eval ρ)::b.eval ρ::a.eval ρ::k.frame.stack) := by
          simp only [cursor,F.eval,k,stack,eq,List.map_cons,Cursor.stack]; rfl
        change (s.cursor ρ).select none = _
        rw [same,Cursor.select_bits _ _ _ _ _ h.1 h.2.1,
          show (word .i32 (x.eval ρ)).bits = x.eval ρ from Nat.mod_eq_of_lt (E.small ρ h.2.2)]
        by_cases z : x.eval ρ = 0
        · rw [ite_eq_left z,z]; rfl
        · rw [ite_eq_right z,taken,decide_eq_true z]; rfl⟩
    else none
  | _ => none

def condition (s : W) :
    Build fun p : E × W => ∀ ρ, (s.cursor ρ).condition = some (p.1.eval ρ,p.2.cursor ρ) :=
  match eq : s.frame.stack with
  | ⟨.i32,x⟩::xs =>
    if h : x.hi < 2^32 then some ⟨(x,s.stack xs),by
      intro ρ
      simp only [Cursor.condition,cursor,F.eval,eq,List.map_cons,V.eval,word,
        show Val.i32.width = 32 from rfl,Nat.mod_eq_of_lt (E.small ρ h)]
      rfl⟩
    else none
  | _ => none

def jump (s : W) (i : Nat) :
    Build fun u : W => ∀ ρ, (s.cursor ρ).branch i = some (.tick (u.eval ρ)) :=
  match eq : s.frame.labels.drop i with
  | ⟨[],ops,[],none⟩::ls =>
    if h : i ≠ s.frame.labels.length then
      some ⟨{s with frame := {s.frame with code := ops,stack := [],labels := ls}},by
        intro ρ
        simp only [Cursor.branch,cursor,F.eval,ite_eq_right h,eq]
        rfl⟩
    else none
  | _ => none

def brIf (s : W) (i : Nat) : Build (s.Rule (.brIf i)) := do
  let c ← s.condition
  let t ← c.val.2.jump i
  return ⟨.split c.val.1 t.val c.val.2,by
    intro ρ
    rw [Edge.split_plan]
    delta Cursor.execute
    simp only [c.property,bind,Option.bind,t.property]
    by_cases h : c.val.1.eval ρ = 0
    · rw [h]; rfl
    · rw [ite_eq_right h,taken,decide_eq_true h]; rfl⟩

def enter (s : W) (bt : BlockType) :
    Build fun arm : Bool → W => ∀ ρ take,
      (s.cursor ρ).enter bt false take = some (.tick ((arm take).eval ρ)) :=
  match ty : s.store.module.blockSig bt,cut : Cursor.splitArms s.frame.code 0 [] none with
  | some ⟨[],rs⟩,some a =>
    if empty : s.frame.stack.length = 0 then
      let label : Label := ⟨[],a.after,rs.reverse,none⟩
      some ⟨fun take => {s with frame := {s.frame with
          code := if take then a.yes else a.no,labels := label::s.frame.labels}},by
        intro ρ take
        have nil := List.length_eq_zero_iff.mp empty
        simp only [Cursor.enter,cursor,F.eval,ty,cut,nil,List.map_nil,bind,Option.bind,
          eval,Cursor.state,label]
        rfl⟩
    else none
  | _,_ => none

def block (s : W) (bt : BlockType) : Build (s.Rule (.block bt)) := do
  let a ← s.enter bt
  return ⟨.next (a.val true),fun ρ => a.property ρ true⟩

def branchIf (s : W) (bt : BlockType) : Build (s.Rule (.branchIf bt)) := do
  let c ← s.condition
  let a ← c.val.2.enter bt
  return ⟨.split c.val.1 (a.val true) (a.val false),by
    intro ρ
    rw [Edge.split_plan]
    delta Cursor.execute
    simp only [c.property,bind,Option.bind,a.property]
    have same (n : Nat) : (n != 0) = taken n := by
      rw [bne,LLVM.beq,taken]; by_cases h : n = 0 <;> simp [h]
    rw [same]
    cases taken (c.val.1.eval ρ) <;> rfl⟩

def leave (s : W) (explicit : Bool) :
    Build fun e : Edge => ∀ ρ, (s.cursor ρ).leave explicit = some (e.plan s ρ) :=
  if ok : s.frame.fn.sig.effect.push = s.frame.stack.map V.ty then
    match eq : s.callers with
    | [] =>
      match st : s.frame.stack with
      | [a] => some ⟨.returned a,by
        intro ρ
        have p : operands (s.cursor ρ).frame.fn.sig.effect.push (s.cursor ρ).frame.stack =
            some ([a.eval ρ],[]) := by
          change operands s.frame.fn.sig.effect.push (s.frame.stack.map _) = _
          rw [ok,st]; exact pop ρ [a] []
        have calls : (s.cursor ρ).callers = [] := by rw [cursor,eq]; rfl
        simp only [Cursor.leave,p,calls,bind,Option.bind]
        cases explicit <;> rfl⟩
      | _ => none
    | f::fs =>
      some ⟨.next {s with frame := {f with stack := s.frame.stack ++ f.stack},callers := fs},by
        intro ρ
        have p : operands (s.cursor ρ).frame.fn.sig.effect.push (s.cursor ρ).frame.stack =
            some (s.frame.stack.map (V.eval ρ),[]) := by
          change operands s.frame.fn.sig.effect.push (s.frame.stack.map _) = _
          rw [ok]; simpa only [List.append_nil,List.map_nil] using pop ρ s.frame.stack []
        have calls : (s.cursor ρ).callers = f.eval ρ :: fs.map (F.eval ρ) := by rw [cursor,eq]; rfl
        simp only [Cursor.leave,p,calls,bind,Option.bind]
        simp only [Edge.plan,eval,cursor,F.eval,List.map_append]
        cases explicit <;> rfl⟩
  else none

def finish (s : W) : Build (s.Rule .finish) :=
  if empty : s.frame.code.length = 0 then
    match eq : s.frame.labels with
    | [] => do
      let a ← s.leave false
      return ⟨a.val,by
        intro ρ
        have codeNil : (s.cursor ρ).frame.code = [] := List.length_eq_zero_iff.mp empty
        have ls : (s.cursor ρ).frame.labels = [] := eq
        change (s.cursor ρ).finish = _
        simp only [Cursor.finish,codeNil,ls]
        exact a.property ρ⟩
    | ⟨[],ops,rs,_⟩::ls =>
      if typesOK : (s.frame.stack.map V.ty == rs) = true then
        some ⟨.next {s with frame := {s.frame with code := ops,labels := ls}},by
          intro ρ
          change (s.cursor ρ).finish = _
          simp only [Cursor.finish,cursor,F.eval,List.length_eq_zero_iff.mp empty,
            eq,mapped,typesOK]
          simp only [Cursor.resume,List.append_nil]; rfl⟩
      else none
    | _ => none
  else none

end Oath.Wasm.LLVM.W
