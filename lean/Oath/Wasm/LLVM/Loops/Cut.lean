import Oath.Wasm.LLVM.Loops.Walk

/- A cut fixes the real BIR block, residual Wasm code, restart labels
   and order of local bindings. The binding order can change on the first
   traversal. Only live values are constrained, on both incoming edges. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Generic (Values Datum Config)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

deriving instance DecidableEq for V

structure Point where
  block : Nat
  fn : Definition
  ops : List Instr
  labels : List Label
  keys : List Nat
  deriving DecidableEq

structure Graph where
  p : Image
  spec : Spec
  head : Nat
  points : List Point

structure Ports where
  slots : List (Nat × Cell)
  regs : List (Nat × E)
  globals : List Value
  ver : Nat := 0

structure Data where
  slots : List (Nat × Datum)
  regs : List (Nat × Nat)
  globals : List Value
  mem : Memory

def Ports.eval (a : Ports) (r : Model) : Data :=
  ⟨a.slots.map (Prod.map id (Cell.value r)),a.regs.map (Prod.map id (E.eval r.env)),
   a.globals,r.mem a.ver⟩

def Ports.src (a : Ports) (id : Nat) (q : Point) : S :=
  {id,block := q.block,pc := 0,get := fun
    | .reg _ => none
    | .slot i => a.slots.lookup i}

def Ports.dst (a : Ports) (q : Point) : T :=
  {frame := {fn := q.fn,code := q.ops,labels := q.labels
             locals := q.keys.map fun i => (i,⟨.i32,(a.regs.lookup i).getD (.reply .f32 i)⟩)}
   globals := a.globals,ver := a.ver}

def Data.locals (a : Data) (q : Point) (rest : Nat → Nat) :=
  q.keys.map fun i => (i,word .i32 ((a.regs.lookup i).getD (rest i)))

def Data.target (a : Data) (p : Image) (q : Point) (rest : Nat → Nat) : State :=
  ⟨{p.inst with globals := a.globals,stores := [],memory := some a.mem},[.i32],
    .run ⟨q.fn,q.ops,a.locals q rest,[],q.labels⟩ []⟩

def Data.meet (a : Data) (k : Graph) (q : Point) (m : BIR.Mode) : Rel :=
  fun t b => ∃ (old : Values) (rest : Nat → Nat),
    (∀ i x, a.slots.lookup i = some x → old (.slot i) = some x) ∧
    b = (.run ⟨k.spec.id,⟨q.block,0,old⟩,[]⟩,{memory := .empty,mode := m}) ∧
    t = a.target k.p q rest

theorem lookup_map {α β : Type} (ls : List (Nat × α)) (f : α → β) (i : Nat) :
    (ls.map (Prod.map id f)).lookup i = (ls.lookup i).map f := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    obtain ⟨j,x⟩ := p
    simp only [List.map_cons,Prod.map_apply,id_eq,List.lookup_cons]
    cases i == j <;> first | exact ih | rfl

theorem Ports.beginSrc {a : Ports} {r : Model} {v : Values}
    (live : ∀ i x, (a.eval r).slots.lookup i = some x → v (.slot i) = some x)
    (id : Nat) (q : Point) (m : BIR.Mode) :
    (a.src id q).start r v m = (.run ⟨id,⟨q.block,0,v⟩,[]⟩,{memory := .empty,mode := m}) := by
  unfold src S.start S.eval
  simp only
  congr 4
  funext j
  cases j with
  | reg => rfl
  | slot i =>
    dsimp only
    cases h : a.slots.lookup i with
    | none => rfl
    | some x =>
      have hit : (a.eval r).slots.lookup i = some (x.value r) := by
        rw [eval,lookup_map,h]; rfl
      exact (live _ _ hit).symm

theorem Ports.beginDst (a : Ports) (r : Model) (p : Image) (q : Point) :
    (a.dst q).eval p r = (a.eval r).target p q r.env.answer := by
  have same : ((a.dst q).frame.locals.map (Prod.map id (V.eval r.env))) =
      (a.eval r).locals q r.env.answer := by
    simp only [dst,Data.locals,eval,List.map_map,Function.comp_def,Prod.map_apply,id_eq,lookup_map]
    apply List.map_congr_left
    intro i _
    cases a.regs.lookup i with
    | none => exact congrArg (Prod.mk i) (mod_word .i32 (r.env.answer i)).symm
    | some => rfl
  change State.mk _ _ (.run ⟨_,_,(a.dst q).frame.locals.map (Prod.map id (V.eval r.env)),_,_⟩ []) = _
  rw [same]; rfl

inductive End where
  | next (a : Ports)
  | ret (x : E) (ver : Nat)
  | fault (kind : Nat) (origin : BIR.Origin) (ver : Nat) (globals : List Value)

def End.post (k : Graph) (r : Model) (m : BIR.Mode) : End → Rel
  | .next a => fun t b => ∃ q ∈ k.points, (a.eval r).meet k q m t b
  | .ret x v => fun t b =>
    (∃ s : BIR.Generic.State, s.id = k.spec.id ∧
      b = (.stop s (.returned (.word (x.eval r.env))),{memory := BIR.Generic.Memory.empty.unwind,mode := m})) ∧
    t.control = .returned [word .i32 (x.eval r.env)] ∧ t.store.poisoned = false ∧
    t.store.globals = k.p.inst.globals ∧ t.store.memory = some (r.mem v) ∧ x.eval r.env < 2^32
  | .fault kind o v globals => fun t b =>
    (∃ s : BIR.Generic.State, s.id = k.spec.id ∧
      b = (.stop s ((Result.trap kind o).exit m r.env),
        {memory := BIR.Generic.Memory.empty.unwind,mode := m})) ∧
    t.control = .trapped .unreachable ∧ t.store.poisoned = true ∧
    t.store.stores = ((k.spec.record kind o).stores k.spec.base).reverse ∧
    t.store.memory = some (r.mem v) ∧ t.store.globals = globals ∧ kind < 9 ∧ 0 < k.spec.physical

def point (s : S) (t : T) : Point :=
  ⟨s.block,t.frame.fn,t.frame.code,t.frame.labels,t.frame.locals.map Prod.fst⟩

def fromSlots (s : S) (a : Ports) :=
  a.slots.all fun x => decide (s.get (.slot x.1) = some x.2)

def fromRegs (t : T) (a : Ports) :=
  t.frame.locals.all fun x => decide (x.2.ty = .i32 ∧ t.frame.locals.lookup x.1 = some x.2 ∧
    ((a.regs.lookup x.1).getD x.2.e) = x.2.e)

theorem memberOf {α : Type} {ls : List (Nat × α)} {i x} (hit : ls.lookup i = some x) :
    (i,x) ∈ ls := by
  induction ls with
  | nil => contradiction
  | cons p ls ih =>
    obtain ⟨j,y⟩ := p
    by_cases h : i = j
    · subst j; rw [List.lookup_cons,LLVM.beq,decide_eq_true rfl] at hit
      change some y = some x at hit
      cases hit; exact .head _
    · rw [List.lookup_cons,LLVM.beq,decide_eq_false h] at hit
      exact .tail _ (ih hit)

theorem rebound {k : Graph} {s : S} {t : T} {a : Ports}
    (ok : s.id = k.spec.id ∧ s.pc = 0 ∧ t.stop = none ∧ t.calls.length = 0 ∧
      t.frame.stack.length = 0 ∧ t.globals = a.globals ∧ t.ver = a.ver ∧ t.log = [] ∧
      point s t ∈ k.points ∧ fromSlots s a ∧ fromRegs t a)
    (r : Model) (v : Values) (m : BIR.Mode) :
    (End.next a).post k r m (t.eval k.p r) (s.start r v m) := by
  obtain ⟨owner,pc,live,calls,stack,globals,ver,log,mem,src,dst⟩ := ok
  let rest := fun i => ((t.frame.locals.lookup i).map fun x => x.e.eval r.env).getD 0
  refine ⟨point s t,mem,(s.eval r v).frame.get,rest,?_,?_,?_⟩
  · intro i x h
    rw [Ports.eval,lookup_map] at h
    obtain ⟨z,hit,rfl⟩ := Option.map_eq_some_iff.mp h
    have member := memberOf hit
    have eq : s.get (.slot i) = some z := of_decide_eq_true (List.all_eq_true.mp src _ member)
    simp [S.eval,eq]
  · simp only [S.start,S.eval,point,owner,pc]
  · have eq : (a.eval r).locals (point s t) rest = t.frame.locals.map (Prod.map id (V.eval r.env)) := by
      simp only [Data.locals,point,Ports.eval,List.map_map,Function.comp_def,lookup_map]
      apply List.map_congr_left
      rintro ⟨i,x⟩ h
      obtain ⟨ty,hit,out⟩ := of_decide_eq_true (List.all_eq_true.mp dst _ h)
      change x.ty = .i32 at ty
      change t.frame.locals.lookup i = some x at hit
      change (a.regs.lookup i).getD x.e = x.e at out
      simp only [Prod.map_apply,id_eq,V.eval,ty,rest,hit,Option.map_some,Option.getD_some]
      cases e : a.regs.lookup i with
      | none => rfl
      | some z => rw [e] at out; change z = x.e at out; rw [out]; rfl
    rw [Data.target,eq]
    simp only [T.eval,T.state,live,T.machine,W.eval,W.cursor,Cursor.state,F.eval,
      List.length_eq_zero_iff.mp calls,List.length_eq_zero_iff.mp stack,globals,ver,log,
      point,List.map_nil,Ports.eval]

structure Case where
  laws : Laws
  result : End

def Case.Validated (k : Graph) (q : Point) (a : Ports) (c : Case) :=
  ∀ r, k.p.live r → Valid c.laws r → ∀ v m, ∃ t b n,
    Segment k.p.limit ((a.dst q).eval k.p r) t ∧
    Ground.Path (Tick k.spec.code) ((a.src k.spec.id q).start r v m) (n+1) b ∧
    c.result.post k r m t b

def Case.replay (k : Graph) (q : Point) (a : Ports) (c : Case) :
    Check (c.Validated k q a) := do
  let cut := if c.result matches .next _ then some k.head else none
  let src ← S.walk k.spec.code c.laws cut (2*k.spec.code.length+1) (a.src k.spec.id q)
  let dst ← T.walk k.p c.laws k.p.limit (a.dst q)
  let s := src.val.1
  let t := dst.val
  match result : c.result with
  | .next b =>
    if h : src.val.2 = none ∧ s.id = k.spec.id ∧ s.pc = 0 ∧ t.stop = none ∧
        t.calls.length = 0 ∧ t.frame.stack.length = 0 ∧ t.globals = b.globals ∧
        t.ver = b.ver ∧ t.log = [] ∧ point s t ∈ k.points ∧ fromSlots s b ∧ fromRegs t b then
      return ⟨by
        intro r live ok v m
        obtain ⟨n,path⟩ := src.property r ok v m
        rw [h.1] at path
        refine ⟨_,_,n,dst.property r live ok,path,?_⟩
        rw [result]; exact rebound h.2 r v m⟩
    else none
  | .ret x u =>
    if h : src.val.2 = some (.word x) ∧ s.id = k.spec.id ∧ t.stop = some (some ⟨.i32,x⟩) ∧
        t.globals = k.p.inst.globals ∧ t.ver = u ∧ k.p.inst.poisoned = false ∧ x.hi < 2^32 then
      return ⟨by
        intro r live ok v m
        obtain ⟨n,path⟩ := src.property r ok v m
        rw [h.1] at path
        refine ⟨_,_,n,dst.property r live ok,path,?_⟩
        rw [result]
        change (End.ret x u).post k r m (t.eval k.p r) _
        simp only [T.eval,T.state,h.2.2.1]
        exact ⟨⟨s.eval r v,h.2.1,rfl⟩,rfl,h.2.2.2.2.2.1,h.2.2.2.1,
          congrArg (some ∘ r.mem) h.2.2.2.2.1,E.small _ h.2.2.2.2.2.2⟩⟩
    else none
  | .fault kind o u globals =>
    if h : src.val.2 = some (.trap kind o) ∧ s.id = k.spec.id ∧ t.stop = some none ∧
        t.log = ((k.spec.record kind o).stores k.spec.base).reverse ∧
        t.ver = u ∧ t.globals = globals ∧ kind < 9 ∧ 0 < k.spec.physical then
      return ⟨by
        intro r live ok v m
        obtain ⟨n,path⟩ := src.property r ok v m
        rw [h.1] at path
        refine ⟨_,_,n,dst.property r live ok,path,?_⟩
        rw [result]
        change (End.fault kind o u globals).post k r m (t.eval k.p r) _
        simp only [T.eval,T.state,h.2.2.1]
        exact ⟨⟨s.eval r v,h.2.1,rfl⟩,rfl,rfl,h.2.2.2.1,
          congrArg (some ∘ r.mem) h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
    else none

def Covers (k : Graph) (q : Point) (a : Ports) (cs : List Case) :=
  ∀ c ∈ cs, c.Validated k q a

def verify (k : Graph) (q : Point) (a : Ports) (cs : List Case) :=
  cs.all fun c => (c.replay k q a).isSome

theorem verified {k q a cs} (ok : verify k q a cs) : Covers k q a cs :=
  fun c mem => checked (x := c.replay k q a) (List.all_eq_true.mp ok c mem)

def Runs (k : Graph) (q : Point) (d : Data) (m : BIR.Mode) (cut : Rel) :=
  ∀ {s i}, d.meet k q m s i → Visit k.p.limit k.spec.code cut s i

theorem executeCase {k q a cs d m cut} (ok : Covers k q a cs)
    (f : (rest : Nat → Nat) → Model) (c : Case) (mem : c ∈ cs)
    (input : ∀ rest, (f rest).env.answer = rest ∧ a.eval (f rest) = d ∧
      k.p.live (f rest) ∧ Valid c.laws (f rest))
    (post : ∀ rest s i, c.result.post k (f rest) m s i → cut s i) :
    Runs k q d m cut := by
  rintro s i ⟨old,rest,bindings,rfl,rfl⟩
  obtain ⟨ans,eq,live,laws⟩ := input rest
  obtain ⟨t,b,n,seg,path,out⟩ := ok c mem _ live laws old m
  rw [Ports.beginDst,ans,eq] at seg
  rw [Ports.beginSrc (by rw [eq]; exact bindings)] at path
  exact ⟨t,b,n,seg,path,post rest _ _ out⟩

end Oath.Wasm.LLVM.Loops
