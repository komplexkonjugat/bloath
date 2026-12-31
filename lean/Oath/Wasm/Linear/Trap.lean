import Oath.Wasm.Linear.Access

namespace Oath.Wasm.Structural.Linear
set_option backward.match.sparseCases false

def store32 (a x : Nat) : Seq :=
  [(.int32 a,[]),(.int32 (signedWord 32 x),[.i32]),(.access 0x36 ⟨2,0⟩,[.i32,.i32])]

def writes (e : Record) :=
  store32 0 (e.kind+1) ++ store32 4 e.origin ++ store32 8 e.fnId ++ store32 12 0

def trapReady (c : Site) (rest : List Instr) (e : Record) :=
  decide (e.kind < 9 ∧ e.origin < 2^32 ∧ e.fnId < 2^32) &&
  (e.stores 0).all (e.stores 0).reverse.contains &&
  ready c (.unreachable::rest) (writes e) && c.ready (.unreachable::rest) []

variable {c : Site} {r : Ram} {ls : Locals} {a x : Nat} {fs : List Frame}
  {rest : List Instr} {e : Record}

def Ram.note (r : Ram) (u : Memory) (a x : Nat) : Ram :=
  {r with mem := u,writes := (a,x)::r.writes.take 3}

theorem write32 (room : a+4 ≤ r.mem.size) (small : x < 2^32) :
    ∃ u, Flow c r ls [] (store32 a x) (r.note u a x) ls [] ∧
      Patch r.mem u a 4 ∧ u.load a 4 = some x := by
  have lt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4))
    (Nat.le_trans room (mem_cap _))
  obtain ⟨u,h⟩ := can_store room x
  have patch := replaced h
  have lit : Flow c r ls [flag a] [(.int32 (signedWord 32 x),[.i32])] r ls [flag x,flag a] := by
    apply Flow.pure
    intro fs rest _
    have eq : intWord .i32 (signedWord 32 x) = flag x :=
      congrArg (word .i32) (BIR.Generic.Integer.encode_value (t := ⟨32,true⟩) small)
    change some (Wasm.Plan.tick (r.run c ls fs rest [intWord .i32 (signedWord 32 x),flag a])) = _
    rw [eq]
  refine ⟨u,(Flow.const32 lt).seq (lit.seq ?_),patch,stored h small⟩
  refine Flow.one (fun env => env.memory patch.pages patch.limit) ?_
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest [flag x,flag a],fs⟩
  change cur.commit ⟨[.i32,.i32],[]⟩ (r.mem.store (flag a).bits 4 (flag x).bits)
    (some ((flag a).bits,(flag x).bits)) = _
  rw [flag_bits lt,flag_bits small,h]; rfl

theorem panic_record (room : 16 ≤ r.mem.size) (k : e.kind < 9) (o : e.origin < 2^32)
    (f : e.fnId < 2^32) :
    ∃ u, Flow c r ls [] (writes e) u ls [] ∧ u.writes = (e.stores 0).reverse ∧
      u.mem.record 0 = some e.words ∧ Patch r.mem u.mem 0 16 := by
  obtain ⟨m₁,t₁,p₁,h₁⟩ := write32 (c := c) (ls := ls) (r := r) (a := 0)
    (Nat.le_trans (by decide) room) (Nat.lt_of_le_of_lt k (by decide : 9 < 2^32))
  let r₁ := r.note m₁ 0 (e.kind+1)
  have size₁ : 16 ≤ m₁.size := by unfold Memory.size; rw [p₁.pages]; exact room
  obtain ⟨m₂,t₂,p₂,h₂⟩ := write32 (c := c) (ls := ls) (r := r₁) (a := 4)
    (Nat.le_trans (by decide) size₁) o
  let r₂ := r₁.note m₂ 4 e.origin
  have size₂ : 16 ≤ m₂.size := by unfold Memory.size; rw [p₂.pages]; exact size₁
  obtain ⟨m₃,t₃,p₃,h₃⟩ := write32 (c := c) (ls := ls) (r := r₂) (a := 8)
    (Nat.le_trans (by decide) size₂) f
  let r₃ := r₂.note m₃ 8 e.fnId
  have size₃ : 16 ≤ m₃.size := by unfold Memory.size; rw [p₃.pages]; exact size₂
  obtain ⟨m₄,t₄,p₄,h₄⟩ := write32 (c := c) (ls := ls) (r := r₃) (a := 12) (x := 0) size₃ (by decide)
  refine ⟨_,((t₁.seq t₂).seq t₃).seq t₄,rfl,?_,?_⟩
  · have one := p₄.load (p₃.load (p₂.load h₁ (by decide)) (by decide)) (by decide)
    have two := p₄.load (p₃.load h₂ (by decide)) (by decide)
    have three := p₄.load h₃ (by decide)
    change m₄.record 0 = _
    simp only [Memory.record,Nat.zero_add,one,two,three,h₄]; rfl
  · exact (((p₁.extend (b := 0) (p := 16) (by decide) (by decide)).trans
      (p₂.extend (by decide) (by decide))).trans (p₃.extend (by decide) (by decide))).trans
      (p₄.extend (by decide) (by decide))

theorem trap_exact (env : Context c r ls fs) (room : 16 ≤ r.mem.size)
    (ok : trapReady c rest e) :
    ∃ t, Segment (r.run c ls fs (handler e ++ rest) []) t ∧ t.trapOK 0 e ∧
      ∃ u, t.store.memory = some u ∧ Patch r.mem u 0 16 := by
  simp only [trapReady,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨k,o,f⟩,contains⟩,check⟩,after⟩ := ok
  obtain ⟨u,flow,stores,record,patch⟩ := panic_record (c := c) (ls := ls) room k o f
  obtain ⟨post,_,lead⟩ := flow.run env check after
  let t := (u.run c ls fs rest []).abort .unreachable
  have typed : t.typed = true := Bool.and_eq_true_iff.mpr ⟨post.healthy,rfl⟩
  refine ⟨t,lead (.last (issuing (post.typed (xs := []) after) typed rfl rfl)),?_,_,rfl,patch⟩
  have code : (externalCode e.kind).isSome := by rw [externalCode,ite_eq_left k]; rfl
  rw [← stores] at contains
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨code,contains⟩⟩,
    decide_eq_true record⟩

end Oath.Wasm.Structural.Linear
