import Oath.Wasm.Linear.Sound
import Oath.BIR.Generic.ReleaseLink

/- A single private function handles every guard. Its three arguments
   are the external code, origin and function id. The fourth word is
   always written, even if the host supplied nonzero initial bytes.
   The stack pointer doubles as a latch: zero is below every frame. -/
namespace Oath.Wasm.Structural.Wrappers
open Linear
set_option backward.match.sparseCases false

def layout (n : Nat) : Layout := ⟨0,n,n,0⟩

def saveArg (addr i : Nat) : Seq :=
  [(.int32 addr,[]),(.localGet i,[.i32]),(.numeric 0xa7,[.i64,.i32]),
   (.access 0x36 ⟨2,0⟩,[.i32,.i32])]

def panic : Seq :=
  [(i64 0,[]),(.globalSet 0,[.i64])] ++
  saveArg 0 0 ++ saveArg 4 1 ++ saveArg 8 2 ++ store32 12 0

def cold : Body := ⟨[(1,.i64)],ops panic ++ [.unreachable,.finish]⟩

def words (e : Record) := [e.kind+1,e.origin,e.fnId]
def literals (e : Record) : Seq :=
  [(i64 (e.kind+1),[]),(i64 e.origin,[.i64]),(i64 e.fnId,[.i64,.i64])]

def raise (i : Nat) (e : Record) : List Instr := ops (literals e) ++ [.call i,.unreachable]

def coldOK (m : Module) (i : Nat) :=
  (m.definition i).any fun f =>
    let c := (top m f).site
    decide (m.signatureAt i = some (signatureOf 3) ∧ f.body = cold) &&
      (m.definition f.index == some f) && (layout 3).matchesFn c &&
      ready c [.unreachable,.finish] panic && c.ready [.unreachable,.finish] []

def raiseOK (c : Site) (rest : List Instr) (i : Nat) (e : Record) :=
  decide (e.kind < 9 ∧ e.origin < 2^32 ∧ e.fnId < 2^32) &&
  (e.stores 0).all (e.stores 0).reverse.contains &&
  ready c (.call i::.unreachable::rest) (literals e) &&
  c.ready (.call i::.unreachable::rest) [.i64,.i64,.i64] && c.ready (.unreachable::rest) [.i64]

def Sealed (t : State) (e : Record) :=
  t.trapOK 0 e ∧ t.store.globals = [raw 0] ∧ t.store.stores = (e.stores 0).reverse

variable {c : Site} {ls : Locals} {fs : List Frame} {r : Ram} {a x i : Nat}
  {e : Record} {rest : List Instr} {t : State} {ns : List Nat}

theorem Sealed.exact (h : Sealed t e) :
    t.control = .trapped .unreachable ∧ t.store.poisoned ∧ t.store.globals = [raw 0] ∧
    (∃ mem, t.store.memory = some mem ∧ mem.record 0 = some [e.kind+1,e.origin,e.fnId,0]) ∧
    (∀ key args, t.reuse key args = none ∧ ∀ init, t.store.invoke key args init = none) ∧
    ∀ u, ¬Step t u := by
  obtain ⟨bad,stop,_,_,mem,hit,rec,_⟩ := trap_record h.1
  refine ⟨stop,bad,h.2.1,⟨mem,hit,rec⟩,fun key args => ⟨?_,poison_blocks bad key args⟩,
    fun _ => poisoned_terminal bad⟩
  rw [State.reuse,stop]

theorem save_arg (room : a+4 ≤ r.mem.size) (small : x < 2^32) (get : Has c ls i x) :
    ∃ u, Flow c r ls [] (saveArg a i) (r.note u a x) ls [] ∧
      Patch r.mem u a 4 ∧ u.load a 4 = some x := by
  have lt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4))
    (Nat.le_trans room (mem_cap _))
  obtain ⟨u,h⟩ := can_store room x
  have p := replaced h
  refine ⟨u,(((Flow.const32 lt).seq (.get get.1 get.2)).seq
    (.wrap (widen32 (Nat.le_of_lt small)))).seq ?_,p,stored h small⟩
  refine Flow.one (fun env => env.memory p.pages p.limit) ?_
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [flag x,flag a],fs⟩
  change cur.commit ⟨[.i32,.i32],[]⟩ (r.mem.store (flag a).bits 4 (flag x).bits)
    (some ((flag a).bits,(flag x).bits)) = _
  rw [flag_bits lt,flag_bits small,h]; rfl

theorem panic_record (room : 16 ≤ r.mem.size) (k : e.kind < 9) (o : e.origin < 2^32)
    (f : e.fnId < 2^32) (args : Readable (layout 3) (input (words e)) c ls) :
    ∃ u, Flow c r ls [] panic u ls [] ∧ u.sp = 0 ∧ u.writes = (e.stores 0).reverse ∧
      u.mem.record 0 = some e.words ∧ Patch r.mem u.mem 0 16 := by
  have get {i n} (hit : lookup (words e) i = some n) : Has c ls i n :=
    (args.get (x := .slot i) (by rw [input,hit]; rfl : input (words e) (.slot i) = some (.word n))).2.2
  let r₀ := {r with sp := 0}
  have latch : Flow c r ls [] [(i64 0,[]),(.globalSet 0,[.i64])] r₀ ls [] :=
    (Flow.lit (by decide : 0 < 2^64)).seq .setSP
  obtain ⟨m₁,t₁,p₁,h₁⟩ := save_arg (r := r₀) (a := 0) (Nat.le_trans (by decide) room)
    (Nat.lt_of_le_of_lt k (by decide : 9 < 2^32)) (get (i := 0) rfl)
  let r₁ := r₀.note m₁ 0 (e.kind+1)
  have size₁ : 16 ≤ m₁.size := by unfold Memory.size; rw [p₁.pages]; exact room
  obtain ⟨m₂,t₂,p₂,h₂⟩ := save_arg (r := r₁) (a := 4) (Nat.le_trans (by decide) size₁)
    o (get (i := 1) rfl)
  let r₂ := r₁.note m₂ 4 e.origin
  have size₂ : 16 ≤ m₂.size := by unfold Memory.size; rw [p₂.pages]; exact size₁
  obtain ⟨m₃,t₃,p₃,h₃⟩ := save_arg (r := r₂) (a := 8) (Nat.le_trans (by decide) size₂)
    f (get (i := 2) rfl)
  let r₃ := r₂.note m₃ 8 e.fnId
  have size₃ : 16 ≤ m₃.size := by unfold Memory.size; rw [p₃.pages]; exact size₂
  obtain ⟨m₄,t₄,p₄,h₄⟩ := write32 (c := c) (ls := ls) (r := r₃) (a := 12) (x := 0) size₃ (by decide)
  refine ⟨_,(((latch.seq t₁).seq t₂).seq t₃).seq t₄,rfl,rfl,?_,?_⟩
  · have one := p₄.load (p₃.load (p₂.load h₁ (by decide)) (by decide)) (by decide)
    have two := p₄.load (p₃.load h₂ (by decide)) (by decide)
    have three := p₄.load h₃ (by decide)
    change m₄.record 0 = _
    simp only [Memory.record,Nat.zero_add,one,two,three,h₄]; rfl
  · exact (((p₁.extend (b := 0) (p := 16) (by decide) (by decide)).trans
      (p₂.extend (by decide) (by decide))).trans (p₃.extend (by decide) (by decide))).trans
      (p₄.extend (by decide) (by decide))

theorem layout_sig {n : Nat} (ok : (layout n).matchesFn c) : c.fn.sig = signatureOf n :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1

theorem suspend (env : Context c r ls fs) (after : c.ready rest [.i64]) :
    Frame.callers c.m result result (c.frame ls rest []::fs) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨env.fn,env.bindings⟩,env.params⟩,after⟩,env.callers⟩

-- A call ends a rank-decreasing segment. The second segment runs in the
-- shared function with the actual suspended stack, including recursion.
def FaultPath (before : Memory) (s : State) (e : Record) :=
  ∃ h t u, Segment s h ∧ Segment h t ∧ Sealed t e ∧ t.store.memory = some u ∧ Patch before u 0 16

theorem shared (env : Context c r ls fs) (room : 16 ≤ r.mem.size)
    (coldLink : coldOK c.m i) (ok : raiseOK c rest i e) :
    FaultPath r.mem (r.run c ls fs (raise i e ++ rest) []) e := by
  obtain ⟨f,defn,good⟩ := any_some coldLink
  simp only [raiseOK,Bool.and_eq_true_iff,decide_eq_true_eq] at good ok
  obtain ⟨⟨⟨⟨⟨sig,body⟩,valid⟩,shape⟩,checks⟩,endOK⟩ := good
  obtain ⟨⟨⟨⟨⟨k,o,id⟩,contains⟩,lits⟩,pre⟩,after⟩ := ok
  have code := widen32 (Nat.le_trans k (by decide : 9 ≤ 2^32))
  have origin := widen32 (Nat.le_of_lt o)
  have fn := widen32 (Nat.le_of_lt id)
  have small : ∀ a ∈ words e, a < 2^64 := by
    intro a h
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> assumption
  let d := (top c.m f).site
  let callers := c.frame ls (.unreachable::rest) []::fs
  have ty : f.sig = signatureOf 3 := layout_sig shape
  obtain ⟨args,_,bindings,inputOK⟩ := installed shape (ns := words e) rfl small
  have saved : Frame.callers c.m result f.sig.effect.push callers := by
    rw [ty]; exact suspend env after
  have inner : Context d r (params (words e)) callers :=
    ⟨env.healthy,env.global,valid,bindings,inputOK,saved⟩
  obtain ⟨u,flow,zero,writes,rec,patch⟩ := panic_record room k o id args
  obtain ⟨post,first,run⟩ := flow.run inner checks endOK
  let t := (u.run d (params (words e)) callers [.finish] []).abort .unreachable
  have final : t.typed := Bool.and_eq_true_iff.mpr ⟨post.healthy,rfl⟩
  have enter : Flow c r ls [] (literals e) r ls ((words e).map raw).reverse :=
    ((Flow.lit code).seq (.lit origin)).seq (.lit fn)
  obtain ⟨_,_,path⟩ := enter.run env lits pre
  have typed : (State.mk (r.install c.m) result (.run (newFrame f (words e)) callers)).typed :=
    inner.typed (xs := []) (rest := f.body.ops) (by rw [body]; exact first)
  refine ⟨_,t,u.mem,path (.last (issuing (env.typed pre) typed rfl
    (Linear.call_step (ns := words e) sig defn ty))),?_,⟨?_,?_,writes⟩,rfl,patch⟩
  · change Segment (r.run d (params (words e)) callers f.body.ops []) t
    rw [body]; exact run (.last (issuing (post.typed (xs := []) endOK) final rfl rfl))
  · have ext : (externalCode e.kind).isSome := by rw [externalCode,ite_eq_left k]; rfl
    rw [← writes] at contains
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨ext,contains⟩⟩,decide_eq_true rec⟩
  · change [raw u.sp] = _; rw [zero]

end Oath.Wasm.Structural.Wrappers
