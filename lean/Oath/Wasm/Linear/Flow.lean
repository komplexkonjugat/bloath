import Oath.Wasm.Linear.Layout

/- A list of stack annotations is erased before serialization. Each
   annotation checks the entire residual region. Flow composes the actual
   Wasm ticks independently of the yet-to-be-attached continuation. -/
namespace Oath.Wasm.Structural.Linear
set_option backward.match.sparseCases false

structure Ram where
  mem : Memory
  sp : Nat
  writes : List (Nat × Nat) := []

def Ram.install (r : Ram) (m : Module) : Instance :=
  ⟨m,some r.mem,[raw r.sp],[],[],false,r.writes⟩

def Ram.run (r : Ram) (c : Site) (ls : Locals) (fs : List Frame) (ops : List Instr) (xs : Stack) : State :=
  ⟨r.install c.m,result,.run (c.frame ls ops xs) fs⟩

def Ram.atPoint (r : Ram) (p : Point) (ls : Locals) (fs : List Frame) :=
  r.run p.site ls fs p.ops []

structure Context (c : Site) (r : Ram) (ls : Locals) (fs : List Frame) : Prop where
  healthy : (r.install c.m).typesOK = true
  global : c.m.allGlobals = [⟨.i64,true⟩]
  fn : (c.m.definition c.fn.index == some c.fn) = true
  bindings : ls.all (fun p => c.ty p.1 == some p.2.ty) = true
  params : (List.range c.fn.sig.params.length).all (fun i => (c.get ls i).isSome) = true
  callers : Frame.callers c.m result c.fn.sig.effect.push fs = true

abbrev Seq := List (Instr × Types)
def ops (s : Seq) := s.map Prod.fst
def ready (c : Site) (rest : List Instr) : Seq → Bool
  | [] => true
  | (op,ts)::s => c.ready (op::(ops s ++ rest)) ts && ready c rest s

variable {c d : Site} {ls ls' : Locals} {fs : List Frame} {r u v : Ram}
  {xs ys zs : Stack} {s t : Seq} {rest : List Instr} {i a : Nat}

theorem Context.typed (e : Context c r ls fs) (ok : c.ready rest (types xs)) :
    (r.run c ls fs rest xs).typed = true :=
  Bool.and_eq_true_iff.mpr ⟨e.healthy,Bool.and_eq_true_iff.mpr ⟨rfl,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨e.fn,e.bindings⟩,e.params⟩,ok⟩,e.callers⟩⟩⟩

theorem Context.move (e : Context c r ls fs) (f : d.fn = c.fn) (m : d.m = c.m) :
    Context d r ls fs := by
  cases d; cases f; cases m
  exact ⟨e.healthy,e.global,e.fn,e.bindings,e.params,e.callers⟩

theorem Context.memory (e : Context c r ls fs) (pages : u.mem.pages = r.mem.pages)
    (limit : u.mem.limit = r.mem.limit) : Context c u ls fs := by
  refine ⟨?_,e.global,e.fn,e.bindings,e.params,e.callers⟩
  have h := e.healthy
  unfold Instance.typesOK at h ⊢
  rw [show (u.install c.m).module = (r.install c.m).module from rfl]
  generalize (r.install c.m).module.allMemories = ms at h ⊢
  cases ms with
  | nil => exact h
  | cons l ms =>
    cases ms with
    | nil =>
      change (_ && (decide (l.lower ≤ u.mem.pages) && u.mem.limit == l.upper.elim 65536 id)) = true
      rw [pages,limit]; exact h
    | cons => exact h

theorem Context.update (e : Context c r ls fs) (ty : c.ty i = some .i64) (n : Nat) :
    Context c r (put ls i (raw n)) fs := by
  refine ⟨e.healthy,e.global,e.fn,?_,?_,e.callers⟩
  · rw [put,List.all_cons,ty]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,List.all_eq_true.mpr (fun z hz =>
      List.all_eq_true.mp e.bindings z (List.mem_filter.mp hz).1)⟩
  · apply List.all_eq_true.mpr
    intro j h
    by_cases eq : j = i
    · subst j; rw [read_after ty]; rfl
    · rw [read_other eq]; exact List.all_eq_true.mp e.params _ h

theorem ready_append (h : ready c rest (s ++ t)) :
    ready c (ops t ++ rest) s ∧ ready c rest t := by
  induction s with
  | nil => exact ⟨rfl,h⟩
  | cons p s ih =>
    obtain ⟨op,ts⟩ := p
    simp only [List.cons_append,ready,ops,List.map_append,List.append_assoc,Bool.and_eq_true_iff] at h ⊢
    exact ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩

structure Flow (c : Site) (r : Ram) (ls : Locals) (xs : Stack) (s : Seq)
    (u : Ram) (ls' : Locals) (ys : Stack) : Prop where
  run : ∀ {fs rest}, Context c r ls fs → ready c rest s → c.ready rest (types ys) →
    Context c u ls' fs ∧ c.ready (ops s ++ rest) (types xs) ∧
      Leads (r.run c ls fs (ops s ++ rest) xs) (u.run c ls' fs rest ys)
  env : ∀ {fs}, Context c r ls fs → Context c u ls' fs

namespace Flow
theorem nil : Flow c r ls xs [] r ls xs := ⟨fun e _ h => ⟨e,h,fun seg => seg⟩,fun e => e⟩

theorem one {op : Instr}
    (update : ∀ {fs}, Context c r ls fs → Context c u ls' fs)
    (tick : ∀ {fs rest}, Context c r ls fs → dispatch (r.run c ls fs (op::rest) xs) =
      some (.tick (u.run c ls' fs rest ys))) :
    Flow c r ls xs [(op,types xs)] u ls' ys := by
  refine ⟨?_,update⟩
  intro fs rest env check after
  have before : c.ready (op::rest) (types xs) := (Bool.and_eq_true_iff.mp check).1
  refine ⟨update env,before,?_⟩
  intro t h
  refine .more (issuing (env.typed before) ((update env).typed after) rfl (tick env)) ?_ h
  change weight (c.frame ls' rest ys) + _ < weight (c.frame ls (op::rest) xs) + _
  simp only [weight,Site.frame,List.length_cons,Nat.succ_add]
  exact Nat.lt_succ_self _

theorem pure {op : Instr}
    (tick : ∀ {fs rest}, Context c r ls fs → dispatch (r.run c ls fs (op::rest) xs) =
      some (.tick (r.run c ls fs rest ys))) :
    Flow c r ls xs [(op,types xs)] r ls ys := one (fun e => e) tick

theorem seq {ls'' : Locals} (x : Flow c r ls xs s u ls' ys) (y : Flow c u ls' ys t v ls'' zs) :
    Flow c r ls xs (s ++ t) v ls'' zs := by
  refine ⟨?_,fun e => y.env (x.env e)⟩
  intro fs rest e ok last
  obtain ⟨left,right⟩ := ready_append ok
  obtain ⟨env,mid,g⟩ := y.run (x.env e) right last
  obtain ⟨_,first,f⟩ := x.run e left mid
  simp only [ops,List.map_append,List.append_assoc]
  exact ⟨env,first,f.thenDo g⟩

theorem get (ty : c.ty i = some .i64) (val : c.get ls i = some (raw a)) :
    Flow c r ls xs [(.localGet i,types xs)] r ls (raw a::xs) := by
  apply pure
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest xs,fs⟩
  change cur.perform (.localGet i) = _
  have h : localType c.fn.sig c.fn.body i = some .i64 := ty
  delta Cursor.perform effect
  dsimp only [cur,Site.frame,Ram.install]
  rw [h]
  change (c.get ls i >>= fun v => cur.emit ⟨[],[.i64]⟩ [v]) = _
  rw [val]; rfl

theorem set (ty : c.ty i = some .i64) :
    Flow c r ls (raw a::xs) [(.localSet i,.i64::types xs)] r (put ls i (raw a)) xs := by
  apply one (fun e => e.update ty a)
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest (raw a::xs),fs⟩
  change cur.perform (.localSet i) = _
  have h : localType c.fn.sig c.fn.body i = some .i64 := ty
  delta Cursor.perform effect
  dsimp only [cur,Site.frame,Ram.install]
  rw [h]
  change (cur.frame.set i (raw a) >>= fun f =>
    Cursor.emit {cur with frame := f} ⟨[.i64],[]⟩ []) = _
  simp only [cur,Frame.set,Site.frame,h]
  rfl

theorem lit (small : a < 2^64) :
    Flow c r ls xs [(i64 a,types xs)] r ls (raw a::xs) := by
  apply pure
  intro fs rest _
  have eq : intWord .i64 (signedWord 64 a) = raw a :=
    congrArg (word .i64) (BIR.Generic.Integer.encode_value (t := ⟨64,true⟩) small)
  change some (Wasm.Plan.tick (r.run c ls fs rest (intWord .i64 (signedWord 64 a)::xs))) = _
  rw [eq]

theorem wrap (small : a < 2^64) :
    Flow c r ls (raw a::xs) [(.numeric 0xa7,.i64::types xs)] r ls (flag a::xs) := by
  apply pure
  intro fs rest _
  change some (Wasm.Plan.tick (r.run c ls fs rest (flag (raw a).bits::xs))) = _
  rw [show (raw a).bits = a from Nat.mod_eq_of_lt small]

theorem two {k b z : Nat} {ty : Val}
    (eff : Numeric.effect k = some (Numeric.binary .i64 ty))
    (computed : Numeric.two k (raw a).bits (raw b).bits = .exact z) :
    Flow c r ls (raw b::raw a::xs) [(.numeric k,.i64::.i64::types xs)] r ls (word ty z::xs) := by
  apply pure
  intro fs rest _
  let cur : Cursor := ⟨r.install c.m,result,c.frame ls rest (raw b::raw a::xs),fs⟩
  change cur.perform (.numeric k) = _
  delta Cursor.perform effect
  dsimp only
  rw [eff]
  change cur.calculate (Numeric.binary .i64 ty) xs (Numeric.two k (raw a).bits (raw b).bits) = _
  rw [computed]
  cases ty <;> rfl

end Flow
end Oath.Wasm.Structural.Linear
