import Oath.Wasm.Complete.Traces

/- Source derivations. Build the function vector from individual BIR
   commands, block boundaries, call sites and trace successors. A loop
   or recursive edge is an index, never an unrolling bound. -/
namespace Oath.Wasm.Structural.Complete
open BIR.Generic (Paired Instruction Code fetch FP Produced)
open Linear (Image Cmd frameOK translate)
open Wrappers (Caller EntrySpec Target)
set_option backward.match.sparseCases false

theorem collect {α β : Type} {r : α → β → Prop} {f : α → Option β} {xs : List α} {ys : List β}
    (pairs : Paired r xs ys) (one : ∀ a b, r a b → f a = some b) : xs.mapM f = some ys := by
  induction pairs with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons,one _ _ h,ih]; rfl

abbrev Key := BIR.Generic.Site
abbrev Item := (Key × Instruction) × Nat
abbrev Piece := Signature × Body

def Row (g : Image) (b : Wrappers.Table) (a : Caller) (l : Layout) (n : Nat)
    (item : Item) (ops : List Instr) :=
  let ((k,i),pc) := item
  k.pc = pc ∧ ends i.action = (pc+1 == n) ∧ links g.p l i.action ∧
    i.origin.all (· < 2^32) ∧ ∃ q, translate g l i.action = some q ∧ ops = Wrappers.code b a l i.origin q

def Arm (g : Image) (b : Wrappers.Table) (a : Caller) (l : Layout) (block : Nat) (ops : List Instr) :=
  let rows := g.p.rows l block
  ∃ body, Paired (Row g b a l rows.length) rows.zipIdx body ∧
    ops = blockTest ((g.plan l).physical l).pc block ++ body.flatten ++ [.finish]

def Function (g : Image) (b : Wrappers.Table) (a : Caller) (e : Option EntrySpec) (l : Layout) (body : Body) :=
  let d := g.plan l
  let p := d.physical l
  let blocks := g.p.blocks l
  frameOK g.space d l ∧ p.pc < 2^32-1 ∧ l.id < 2^32 ∧ blocks.contains 0 ∧
    blocks.all (· < 2^32) ∧ ∃ arms, Paired (Arm g b a l) blocks arms ∧
      body = ⟨[(p.pc+1-p.arity,.i64)],Wrappers.prologue g l b.handler e ++
        Linear.ops (Linear.spChange 0x7d d.size) ++ [.loop .empty] ++
        arms.flatten ++ [.unreachable,.finish,.unreachable,.finish]⟩

def Internal (g : Image) (b : Wrappers.Table) (key : Target) (v : Piece) :=
  ∃ l, lookup g.p.functions key.1 = some l ∧ v.1 = signatureOf ((g.plan l).physical l).arity ∧
    Function g b (some key.2) none l v.2

def Exported (g : Image) (b : Wrappers.Table) (e : EntrySpec) (v : Piece) :=
  ∃ l, Wrappers.exportLayout g e = some l ∧ v.1 = signatureOf ((g.plan l).physical l).arity ∧
    Function g b none (some e) l v.2

variable {g : Image} {b : Wrappers.Table} {a : Caller} {l : Layout} {e : Option EntrySpec}
  {block : Nat} {xs : List Instr} {body : Body} {p : Program} {fuel : Nat} {k : Key}

theorem Arm.build (ok : Arm g b a l block xs) : Wrappers.armCode g b a l block = some xs := by
  obtain ⟨rows,paired,rfl⟩ := ok
  unfold Wrappers.armCode
  dsimp only
  refine Option.bind_eq_some_iff.mpr ⟨rows,collect paired ?_,rfl⟩
  rintro ⟨⟨k,i⟩,pc⟩ _ ⟨pos,last,targets,origin,q,code,rfl⟩
  have first := Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr pos,beq_iff_eq.mpr last⟩
  have second := Bool.and_eq_true_iff.mpr ⟨targets,origin⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,Option.bind_eq_some_iff.mpr ⟨(),?_,
    Option.bind_eq_some_iff.mpr ⟨q,code,rfl⟩⟩⟩
  · unfold guard; exact ite_eq_left first
  · unfold guard; exact ite_eq_left second

theorem Function.build (ok : Function g b a e l body) :
    Wrappers.bodyOf g b a e l = some body := by
  obtain ⟨layout,pc,id,entry,small,arms,paired,rfl⟩ := ok
  have built := collect paired (f := Wrappers.armCode g b a l) (fun _ _ h => h.build)
  simp only [Wrappers.bodyOf,layout,decide_eq_true pc,decide_eq_true id,entry,small,built]; rfl

theorem vector {priv pub : List Piece} (x : Paired (Internal g b) b.calls priv)
    (y : Paired (Exported g b) b.exports pub) :
    Wrappers.pieces g b = some ((signatureOf 3,Wrappers.cold)::(priv ++ pub)) := by
  unfold Wrappers.pieces
  refine Option.bind_eq_some_iff.mpr ⟨priv,collect x ?_,
    Option.bind_eq_some_iff.mpr ⟨pub,collect y ?_,rfl⟩⟩
  · rintro key ⟨s,v⟩ ⟨l,hit,sig,row⟩
    dsimp only at sig row
    rw [hit,Option.bind_eq_bind,Option.bind_some,row.build,sig]; rfl
  · rintro e ⟨s,v⟩ ⟨l,hit,sig,row⟩
    dsimp only at sig row
    rw [hit,Option.bind_eq_bind,Option.bind_some,row.build,sig]; rfl

inductive Allocation (p : Program) : Nat → Key → Heap.Map → List Heap.Part → Prop where
  | last {k i d q n} : fetch p.code k = some i → Heap.lower d i.action = some q → q.after = none →
      Allocation p (n+1) k d [⟨d.top,record k.definition i.origin 3,q.cmd⟩]
  | next {k i d q n d' ps} : fetch p.code k = some i → Heap.lower d i.action = some q →
      q.after = some d' → Allocation p n (Heap.successor k q.jump) d' ps →
      Allocation p (n+1) k d (⟨d.top,record k.definition i.origin 3,q.cmd⟩::ps)

theorem Allocation.build {d : Heap.Map} {ps : List Heap.Part} (s : Allocation p fuel k d ps) :
    Heap.trace p fuel k d = some ps := by
  induction s with
  | last hit low endAt =>
    simp only [Heap.trace,hit,bind,Option.bind,low,endAt]; rfl
  | next hit low more _ ih =>
    simp only [Heap.trace,hit,bind,Option.bind,low,more,Option.elim,ih]; rfl

inductive Numeric (p : Code) : Nat → Key → Float.Map → Float.Body → Prop where
  | ret {k i d r n x} : fetch p k = some i → i.action = .ret r → d.arg 64 r = some x →
      Numeric p (n+1) k d ⟨0,x.read⟩
  | choose {k i d cond yes no n m x y} : fetch p k = some i → i.action = .branch cond yes no →
      d.arg 1 cond = some m → Float.arm p n (Heap.successor k (some yes)) d = some x →
      Float.arm p n (Heap.successor k (some no)) d = some y →
      Numeric p (n+1) k d ⟨0,Float.select m x y⟩
  | next {k i d n q v} : fetch p k = some i → (∀ r, i.action ≠ .ret r) →
      (∀ j a b, i.action ≠ .branch j a b) → Float.lower d i.action = some q →
      Numeric p n (Heap.successor k q.next.jump) q.next.map v →
      Numeric p (n+1) k d ⟨q.count+v.count,q.code ++ v.code⟩

private def continueAt (code : Code) (n : Nat) (k : Key) (d : Float.Map)
    (i : Instruction) : Option Float.Body := do
  match i.action with
  | .ret r => return ⟨0,(← d.arg 64 r).read⟩
  | .branch cond y no =>
    let m ← d.arg 1 cond
    let x ← Float.arm code n (Heap.successor k (some y)) d
    let z ← Float.arm code n (Heap.successor k (some no)) d
    return ⟨0,Float.select m x z⟩
  | op =>
    let q ← Float.lower d op
    let tail ← Float.trace code n (Heap.successor k q.next.jump) q.next.map
    return ⟨q.count+tail.count,q.code ++ tail.code⟩

theorem Numeric.build {code : Code} {d : Float.Map} {v : Float.Body} (s : Numeric code fuel k d v) :
    Float.trace code fuel k d = some v := by
  induction s with
  | @ret k i d r n x hit ret arg =>
    change (fetch code k >>= continueAt code n k d) = _
    simp only [continueAt,hit,bind,Option.bind,ret,arg]; rfl
  | @choose k i d cond yes no n m x y hit act mask a b =>
    change (fetch code k >>= continueAt code n k d) = _
    simp only [continueAt,hit,bind,Option.bind,act,mask,a,b]; rfl
  | @next k i d n q v hit nr nb low _ ih =>
    change (fetch code k >>= continueAt code n k d) = _
    rw [hit,Option.bind_eq_bind,Option.bind_some,continueAt]
    suffices (do
        let line ← Float.lower d i.action
        let tail ← Float.trace code n (Heap.successor k line.next.jump) line.next.map
        return Float.Body.mk (line.count+tail.count) (line.code ++ tail.code) : Option Float.Body) =
        some ⟨q.count+v.count,q.code ++ v.code⟩ by
      generalize i.action = act at nr nb this ⊢
      cases act <;> first | exact this | exact False.elim (nr _ rfl) | exact False.elim (nb _ _ _ rfl)
    rw [low,Option.bind_eq_bind,Option.bind_some,ih]; rfl

def TracePlan (leaf : Leaf) (t : Trace) :=
  let origin : Key := ⟨leaf.p.entry,0,0⟩
  match t with
  | .heap ps => leaf.kind = Fragment.heap ∧
    Allocation leaf.p leaf.heap.count origin (Heap.arguments leaf.widths.length) ps
  | .registers b => leaf.kind = Fragment.registers ∧ Numeric leaf.p.code leaf.heap.count origin
    (Float.arguments leaf.widths) b

theorem TracePlan.build {leaf : Leaf} {t : Trace} (h : TracePlan leaf t) : leaf.trace = some t := by
  cases t with
  | heap ps =>
    obtain ⟨kind,plan⟩ := h
    have built : leaf.heap.parts = some ps := plan.build
    rw [Leaf.trace,kind]; exact Option.map_eq_some_iff.mpr ⟨_,built,rfl⟩
  | registers b =>
    obtain ⟨kind,plan⟩ := h
    have built : leaf.fp.body = some b := plan.build
    rw [Leaf.trace,kind]; exact Option.map_eq_some_iff.mpr ⟨_,built,rfl⟩

-- This applies also to the scalar implementation of every SIMD lane.
-- Even a neutral right operand requires an actual arithmetic reply.
def signaling (f : FP) (x : Nat) := f.infinity < f.mag x ∧ f.mag x < f.nan

theorem no_elision {tag x : Nat} {f : FP} (op : 16 ≤ tag ∧ tag ≤ 19) (y : Nat)
    (signal : signaling f x) :
    Oath.Wasm.Numeric.two (Float.arithOp f tag) x y = .arithmetic f f.nan ∧
      ¬Produced f (f.binary tag x y) x ∧
      permits f (floatType f) f.nan x (fun _ => canonicalPair f x y) = false := by
  have nan := BIR.Generic.Safety.nan_binary (x := x) (y := y) f
    (Nat.lt_of_le_of_lt op.2 (by decide : 19 < 21)) (.inl signal.1)
  have fail : ¬Produced f f.nan x := fun h => Nat.not_le_of_lt signal.2 (Produced.quiet.mp h).2
  rw [(Float.arithmetic_op f x y op).2,nan]
  exact ⟨rfl,fail,Bool.eq_false_iff.mpr fun ok =>
    fail ((scalar_choice f f.nan_lt).mp (permits_iff.mp ok)).produced⟩

end Oath.Wasm.Structural.Complete
