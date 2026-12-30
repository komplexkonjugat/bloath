import Oath.Wasm.LLVM.Launch

/- Preserve all sections around code and the complete framed bytes of
   every unselected body. Decoding the instruction list alone would lose
   changes to padded LEB fields. The selected indices are reconstructed
   from the consumer's export names in the baseline. -/
namespace Oath.Wasm.LLVM
set_option backward.match.sparseCases false

structure Layout where
  before : Bytes
  bodies : List (Bytes × Body)
  after : Bytes

def rawBody : Read (Bytes × Body) := fun input => do
  let (b,tail) ← functionBody input
  let raw := input.take (input.length-tail.length)
  guard (functionBody raw = some (b,[]))
  return ((raw,b),tail)

def scanCode : Nat → Bytes → Option Layout
  | n+1,id::rest => do
    let (size,xs) ← u32 rest
    if id = 10 then
      let (bodies,tail) ← frame size (vec rawBody) xs
      return ⟨[],bodies,tail⟩
    else
      let (_,tail) ← fixed size xs
      let l ← scanCode n tail
      return {l with before := id :: (rest.take (rest.length-tail.length) ++ l.before)}
  | _,_ => none

def layout (bs : Bytes) := scanCode bs.length (bs.drop 8)

def preserves {α : Type} [DecidableEq α] (selected : List Nat) :
    Nat → List α → List α → Bool
  | _,[],[] => true
  | i,x::xs,y::ys => (selected.any (fun n => decide (i = n)) || decide (x = y)) &&
      preserves selected (i+1) xs ys
  | _,_,_ => false

theorem preserved {α : Type} [DecidableEq α] {sel : List Nat} {xs ys : List α} {i j : Nat}
    (h : preserves sel i xs ys) (outside : i+j ∉ sel) :
    Wasm.lookup xs j = Wasm.lookup ys j := by
  induction xs generalizing ys i j with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      cases j with
      | zero =>
        rcases Bool.or_eq_true_iff.mp head with inside|eq
        · obtain ⟨n,mem,e⟩ := List.any_eq_true.mp inside
          exact False.elim (outside (of_decide_eq_true e ▸ mem))
        · rw [of_decide_eq_true eq]; rfl
      | succ j =>
        exact ih tail (by rw [Nat.succ_add]; exact outside)

def Isolated (xs : List Target) (old new : Bytes) :=
  ∃ (m n : Module) (a b : Layout) (ids : List Nat),
    validate old = some m ∧ validate new = some n ∧
    m.funcImports.length = 0 ∧ n.funcImports.length = 0 ∧
    layout old = some a ∧ layout new = some b ∧
    a.before = b.before ∧ a.after = b.after ∧
    a.bodies.map Prod.snd = m.code ∧ b.bodies.map Prod.snd = n.code ∧
    (∀ i ∈ ids, ∃ t ∈ xs, m.exported t.symbol = some i ∧ n.exported t.symbol = some i) ∧
    ∀ i, i ∉ ids → Wasm.lookup a.bodies i = Wasm.lookup b.bodies i ∧
      Wasm.lookup m.code i = Wasm.lookup n.code i

def isolate (xs : List Target) (old new : Bytes) : Bool :=
  (validate old).any fun m => (validate new).any fun n =>
  (layout old).any fun a => (layout new).any fun b =>
    let ids := xs.filterMap fun t => m.exported t.symbol
    decide (m.funcImports.length = 0 ∧ n.funcImports.length = 0 ∧
      a.before = b.before ∧ a.after = b.after ∧
      a.bodies.map Prod.snd = m.code ∧ b.bodies.map Prod.snd = n.code) &&
    xs.all (fun t => decide (m.exported t.symbol = n.exported t.symbol)) &&
    preserves ids 0 a.bodies b.bodies && preserves ids 0 m.code n.code

theorem isolated {xs : List Target} {old new : Bytes} (h : isolate xs old new) :
    Isolated xs old new := by
  obtain ⟨m,vm,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨n,vn,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨a,la,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨b,lb,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨h,decoded⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,raw⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,syms⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨mi,ni,pre,post,ca,cb⟩ := of_decide_eq_true h
  refine ⟨m,n,a,b,xs.filterMap fun t => m.exported t.symbol,vm,vn,mi,ni,la,lb,pre,post,ca,cb,?_,?_⟩
  · intro i mem
    obtain ⟨t,mt,eq⟩ := List.mem_filterMap.mp mem
    exact ⟨t,mt,eq,(of_decide_eq_true (List.all_eq_true.mp syms t mt)).symm.trans eq⟩
  · intro i outside
    rw [← Nat.zero_add i] at outside
    exact ⟨preserved raw outside,preserved decoded outside⟩

end Oath.Wasm.LLVM
