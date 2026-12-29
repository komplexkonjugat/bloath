import Oath.Wasm.Progress

/- Split the stack checker into a static part (types at an instruction
   boundary) and a dynamic part (the frame's bindings and the caller
   chain). The latter is shared by every instruction of an expression. -/
namespace Oath.Wasm.Structural
set_option backward.match.sparseCases false

abbrev Locals := List (Nat × Value)

structure Site where
  m : Module
  fn : Definition
  labels : List Label

def store (m : Module) : Instance :=
  {module := m, memory := Memory.allocate ⟨1,some 1⟩, globals := [], tables := [], data := []}

def result : Types := [.i64]

def Site.frame (c : Site) (ls : Locals) (ops : List Instr) (xs : Stack) : Frame :=
  ⟨c.fn,ops,ls,xs,c.labels⟩

def Site.atOps (c : Site) (ls : Locals) (fs : List Frame) (ops : List Instr) (xs : Stack) : State :=
  ⟨store c.m,result,.run (c.frame ls ops xs) fs⟩

def Site.ready (c : Site) (ops : List Instr) (ts : Types) : Bool :=
  Frame.regions c.m c.fn ts ops c.labels

def Site.get (c : Site) (ls : Locals) (i : Nat) := (c.frame ls [] []).get i
def Site.ty (c : Site) (i : Nat) := localType c.fn.sig c.fn.body i

theorem Site.get_move {c d : Site} (fn : d.fn = c.fn) (ls : Locals) (i : Nat) :
    d.get ls i = c.get ls i := by
  cases c; cases d; cases fn; rfl

structure Env (c : Site) (ls : Locals) (fs : List Frame) : Prop where
  healthy : (store c.m).typesOK = true
  fn : (c.m.definition c.fn.index == some c.fn) = true
  bindings : ls.all (fun p => c.ty p.1 == some p.2.ty) = true
  params : (List.range c.fn.sig.params.length).all (fun i => (c.get ls i).isSome) = true
  callers : Frame.callers c.m result c.fn.sig.effect.push fs = true

variable {c : Site} {ls : Locals} {fs : List Frame} {ops : List Instr} {xs : Stack}

theorem Env.typed (e : Env c ls fs) (ok : c.ready ops (types xs) = true) :
    (c.atOps ls fs ops xs).typed = true :=
  Bool.and_eq_true_iff.mpr ⟨e.healthy,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨e.fn,e.bindings⟩,e.params⟩,ok⟩,e.callers⟩⟩⟩

theorem issuing {s t : State} (a : s.typed = true) (b : t.typed = true)
    (out : t.out = s.out) (h : dispatch s = some (.tick t)) :
    issue s = some (.tick t) := by
  unfold issue
  rw [ite_eq_left a]
  exact Option.filter_eq_some_iff.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨decide_eq_true out,b⟩⟩

def Leads (s t : State) := ∀ {u}, Segment t u → Segment s u

theorem Leads.thenDo {s t u : State} (a : Leads s t) (b : Leads t u) : Leads s u :=
  fun h => a (b h)

theorem straight {op : Instr} {ys : Stack} (e : Env c ls fs)
    (before : c.ready (op::ops) (types xs) = true) (after : c.ready ops (types ys) = true)
    (d : dispatch (c.atOps ls fs (op::ops) xs) = some (.tick (c.atOps ls fs ops ys))) :
    Leads (c.atOps ls fs (op::ops) xs) (c.atOps ls fs ops ys) := by
  intro u h
  refine .more (issuing (e.typed before) (e.typed after) rfl d) ?_ h
  simp only [rank,Site.atOps,weight,Site.frame,List.length_cons,Nat.succ_add]
  exact Nat.lt_succ_self _

def raw (n : Nat) := word .i64 n
def flag (n : Nat) := word .i32 n

def Readable (l : Layout) (v : BIR.Generic.Values) (c : Site) (ls : Locals) : Prop :=
  ∀ x d, v x = some d → ∃ n, d = .word n ∧ n < 2^64 ∧ l.has x = true ∧
    c.ty (l.addr x) = some .i64 ∧ c.get ls (l.addr x) = some (raw n)

theorem Readable.get {l : Layout} {v : BIR.Generic.Values} (r : Readable l v c ls)
    {x : BIR.Loc} {n : Nat} (h : v x = some (.word n)) :
    n < 2^64 ∧ l.has x = true ∧ c.ty (l.addr x) = some .i64 ∧
      c.get ls (l.addr x) = some (raw n) := by
  obtain ⟨_,eq,rest⟩ := r x _ h
  cases eq; exact rest

theorem get_word {i n : Nat} (ty : c.ty i = some .i64) (val : c.get ls i = some (raw n)) :
    dispatch (c.atOps ls fs (.localGet i::ops) xs) =
      some (.tick (c.atOps ls fs ops (raw n::xs))) := by
  change Cursor.perform ⟨store c.m,result,c.frame ls ops xs,fs⟩ (.localGet i) = _
  have h : localType c.fn.sig c.fn.body i = some .i64 := ty
  delta Cursor.perform effect
  dsimp only [Site.frame,store]
  rw [h]
  change (c.get ls i >>= fun v =>
    Cursor.emit ⟨store c.m,result,c.frame ls ops xs,fs⟩ ⟨[],[.i64]⟩ [v]) = _
  rw [val]
  rfl

def put (ls : Locals) (i : Nat) (v : Value) :=
  (i,v)::ls.filter (fun p => p.1 != i)

theorem set_word {i n : Nat} (ty : c.ty i = some .i64) :
    dispatch (c.atOps ls fs (.localSet i::ops) (raw n::xs)) =
      some (.tick (c.atOps (put ls i (raw n)) fs ops xs)) := by
  change Cursor.perform ⟨store c.m,result,c.frame ls ops (raw n::xs),fs⟩ (.localSet i) = _
  have h : localType c.fn.sig c.fn.body i = some .i64 := ty
  delta Cursor.perform effect
  dsimp only [Site.frame,store]
  rw [h]
  change ((c.frame ls ops (raw n::xs)).set i (raw n) >>= fun f =>
    Cursor.emit ⟨store c.m,result,f,fs⟩ ⟨[.i64],[]⟩ []) = _
  simp only [Frame.set,Site.frame,h]
  rfl

theorem literal_word {n : Nat} (small : n < 2^64) :
    dispatch (c.atOps ls fs (i64 n::ops) xs) =
      some (.tick (c.atOps ls fs ops (raw n::xs))) := by
  have eq : intWord .i64 (signedWord 64 n) = raw n :=
    congrArg (word .i64) (BIR.Generic.Integer.encode_value (t := ⟨64,true⟩) small)
  change some (Plan.tick (c.atOps ls fs ops (intWord .i64 (signedWord 64 n)::xs))) = _
  rw [eq]

theorem two_words {op a b z : Nat} {t : Val}
    (eff : Numeric.effect op = some (Numeric.binary .i64 t))
    (computed : Numeric.two op (raw a).bits (raw b).bits = .exact z) :
    dispatch (c.atOps ls fs (.numeric op::ops) (raw b::raw a::xs)) =
      some (.tick (c.atOps ls fs ops (word t z::xs))) := by
  let stack := raw b::raw a::xs
  let cursor : Cursor := ⟨store c.m,result,c.frame ls ops stack,fs⟩
  change cursor.perform (.numeric op) = _
  delta Cursor.perform effect
  dsimp only
  rw [eff]
  change cursor.calculate (Numeric.binary .i64 t) xs (Numeric.two op (raw a).bits (raw b).bits) = _
  rw [computed]
  cases t <;> rfl

end Oath.Wasm.Structural
