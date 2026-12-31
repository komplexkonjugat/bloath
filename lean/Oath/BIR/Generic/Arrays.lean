import Oath.BIR.Generic.Scalar

/- Fixed arrays carry their live extent. A view of a borrowed array
   also checks the static extent; a slice uses the length of its list.
   All the results below are about the guard or instruction executed
   by dispatch. In particular no saved length is a premise for a read. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem fill_step (value : operand s width src = some v) (size : n < 2^64)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    let a := fun _ : Nat => v
    let t := s.write (.reg d) (.owned width n a)
    execute p mode s m {action := .fill d n src width} = .tick (.run t) m ∧
      t.frame.get (.reg d) = some (.owned width n a) ∧
      (∀ i, i < n → a i = v ∧ a i < 2^width) ∧
      t.saved = s.saved ∧ ∀ x, x ≠ .reg d → t.frame.get x = s.frame.get x := by
  intro a t
  refine ⟨?_,?_,fun _ _ => ⟨rfl,(operand_iff.mp value).2⟩,rfl,fun x ne => (assign_frame s _ x _ ne).1⟩
  · simp [execute,initializer,guard,size,value,t,a]
  · simp [t,Stack.write,Frame.write]

theorem fill_invalid (read : word s src = some v) (bad : 2^width ≤ v ∨ 2^64 ≤ n)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    execute p mode s m {action := .fill d n src width} = finish s m .unsupported := by
  have fail : initializer s width n src = none := by
    rcases bad with bad | bad
    · have invalid : operand s width src = none := by simp [operand,read,guard]; exact bad
      simp [initializer,invalid]
    · simp [initializer,guard,Nat.not_lt.mpr bad]
  simp only [execute,fail]

def arrayView (s : State) (m : Memory) (slot width n : Nat) (a : Nat → Nat) : View :=
  ⟨n,a,some fun i v => (s.write (.slot slot) (.owned width n (storeByte a i v)),m)⟩

theorem owned_view {s : State} (live : s.frame.get (.slot slot) = some (.owned w n a))
    (size : n < 2^64) (m : Memory) :
    view s m slot (some ⟨w,.owned n⟩) = some (arrayView s m slot w n a) := by
  simp [view,live,guard,size,arrayView]

theorem slice_view {s : State} (live : s.frame.get (.slot slot) = some (.slice w xs))
    (extent : e = none ∨ e = some xs.length) (size : xs.length < 2^64) (m : Memory) :
    view s m slot (some ⟨w,.slice e⟩) = some ⟨xs.length,sliceWord xs,none⟩ := by
  rcases extent with rfl | rfl <;> simp [view,live,guard,size]

theorem owned_mismatch {s : State} (live : s.frame.get (.slot slot) = some (.owned w n a))
    (wrong : shape ≠ Shape.mk w (.owned n) ∨ 2^64 ≤ n) (m : Memory) :
    view s m slot (some shape) = none := by
  rcases wrong with bad | bad
  · simp [view,live,guard,bad]
  · simp [view,live,guard,Nat.not_lt.mpr bad]

theorem slice_mismatch {s : State} (live : s.frame.get (.slot slot) = some (.slice w xs))
    (wrong : shape ≠ Shape.mk w (.slice none) ∧ shape ≠ Shape.mk w (.slice (some xs.length)))
    (m : Memory) : view s m slot (some shape) = none := by
  simp [view,live,guard,wrong]

-- A default used to totalize the read function is unreachable in bounds.
theorem slice_lookup (xs : List Nat) (i : Nat) :
    Wire.itemAt xs i = if i < xs.length then some (sliceWord xs i) else none := by
  induction xs generalizing i with
  | nil => simp [Wire.itemAt]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [sliceWord,Wire.itemAt,List.length_cons,Nat.succ_lt_succ_iff]
      exact ih i

theorem length_step (live : view s m slot (some shape) = some a)
    (p : Code) (mode : Mode) (d : Nat) :
    execute p mode s m {action := .length d slot (some shape)} = .tick (.run (write s d a.size)) m ∧
      (write s d a.size).frame.get (.slot slot) = s.frame.get (.slot slot) := by
  exact ⟨by simp only [execute,live],(assign_frame s (.reg d) (.slot slot) _ (by nofun)).1⟩

-- The two proof failures have distinct causes in the slice machine.
-- Both have the same generic observation. Only the final branch traps.
def permits (i : Nat) : Bounds → Bool
  | .checked | .proved => true
  | .indexMax max => decide (i ≤ max)

def indexCase (n i : Nat) (b : Bounds) (hit maximum proof outside : α) : α :=
  if permits i b then
    if i < n then hit else if b = .proved then proof else outside
  else maximum

def accessResult (s : State) (m : Memory) (o : Origin) (n i : Nat) (b : Bounds) (t : State) :
    Packets.Op (.run s) :=
  indexCase n i b (.tick (.run t) m) (finish s m (.proofGap o))
    (finish s m (.proofGap o)) (finish s m (.trap 3 o))

theorem checked_index (ix : c.index s = some i)
    (evaluation : c.eval s m = some (if i < n then .ok (t,m) else .error 3))
    (o : Origin) (b : Bounds) : checked s m o c b = accessResult s m o n i b t := by
  cases b with
  | checked | proved =>
    by_cases h : i < n <;> simp [checked,checked.resolve,evaluation,accessResult,indexCase,permits,h]
  | indexMax max =>
    by_cases h : i ≤ max
    · rw [(index_max ix m o max).2 h]
      by_cases ok : i < n <;>
        simp [checked,checked.resolve,evaluation,accessResult,indexCase,permits,ok,h]
    · rw [(index_max ix m o max).1 (Nat.lt_of_not_ge h)]
      simp [accessResult,indexCase,permits,h]

theorem load_iff (live : view s m slot (some shape) = some a) (ix : operand s 64 r = some i) :
    Precondition (.load d slot r shape) s m ↔ i < a.size ∧ a.read i < 2^shape.width := by
  by_cases h : i < a.size
  · simp [Precondition,Check.eval,live,ix,readAt,h,Option.bind_eq_some_iff,guard]
  · simp [Precondition,Check.eval,live,ix,readAt,h]

theorem load_step (live : view s m slot (some shape) = some a) (ix : operand s 64 r = some i)
    (small : i < a.size → a.read i < 2^shape.width) (d : Nat) (o : Origin) (b : Bounds) :
    checked s m o (.load d slot r shape) b =
      accessResult s m o a.size i b (write s d (a.read i)) := by
  apply checked_index (by exact ix)
  by_cases h : i < a.size
  · simp [Check.eval,live,ix,readAt,h,guard,small h]
  · simp [Check.eval,live,ix,readAt,h]

theorem store_step {s : State} (live : s.frame.get (.slot slot) = some (.owned w n a))
    (size : n < 2^64) (ix : operand s 64 r = some i) (value : operand s w src = some v)
    (m : Memory) (o : Origin) (b : Bounds) :
    let t := s.write (.slot slot) (.owned w n (storeByte a i v))
    let c := Check.store slot r src ⟨w,.owned n⟩
    (Precondition c s m ↔ i < n) ∧ checked s m o c b = accessResult s m o n i b t := by
  intro t c
  have eval : c.eval s m = some (if i < n then .ok (t,m) else .error 3) := by
    simp [c,Check.eval,owned_view live size m,arrayView,ix,value,t]
  refine ⟨?_,checked_index (c := c) (s := s) ix eval o b⟩
  by_cases h : i < n <;> simp [Precondition,eval,h]

-- The successful store preserves the size, every register (including
-- both indices), unrelated slots, the caller stack and the entire heap.
theorem store_frame {s : State} (live : s.frame.get (.slot slot) = some (.owned w n a))
    (size : n < 2^64) (ix : operand s 64 r = some i) (value : operand s w src = some v)
    (hit : i < n) (m : Memory) (o : Origin) :
    let next := storeByte a i v
    let t := s.write (.slot slot) (.owned w n next)
    checked s m o (.store slot r src ⟨w,.owned n⟩) .checked = .tick (.run t) m ∧
      view t m slot (some ⟨w,.owned n⟩) = some (arrayView t m slot w n next) ∧
      t.id = s.id ∧ t.saved = s.saved ∧ t.frame.pc = s.frame.pc+1 ∧
      (∀ x, x ≠ .slot slot → t.frame.get x = s.frame.get x) ∧
      (∀ j, j < n → a j < 2^w → next j < 2^w) := by
  intro next t
  refine ⟨?_,owned_view (by simp [t,Stack.write,Frame.write]) size m,rfl,rfl,rfl,
    fun x ne => (assign_frame s _ x _ ne).1,?_⟩
  · rw [(store_step live size ix value m o .checked).2]
    simp only [accessResult,indexCase,permits,ite_true,ite_eq_left hit,t,next]
  · intro j _ small
    by_cases same : j = i
    · rw [same,show next i = v from load_store_same ..]
      exact (operand_iff.mp value).2
    · rw [show next j = a j from load_store_other _ _ _ _ same]
      exact small

theorem read_after_write {s : State} (live : s.frame.get (.slot slot) = some (.owned w n a))
    (size : n < 2^64) (ix : operand s 64 r = some i) (value : operand s w src = some v)
    (hit : i < n) (jx : operand s 64 q = some j) (inside : j < n) (small : j ≠ i → a j < 2^w)
    (m : Memory) (o : Origin) (d : Nat) :
    let t := s.write (.slot slot) (.owned w n (storeByte a i v))
    let load := checked t m o (.load d slot q ⟨w,.owned n⟩) .checked
    checked s m o (.store slot r src ⟨w,.owned n⟩) .checked = .tick (.run t) m ∧
      (j = i → load = .tick (.run (write t d v)) m) ∧
      (j ≠ i → load = .tick (.run (write t d (a j))) m) := by
  intro t load
  obtain ⟨step,now,_,_,_,frame,_⟩ := store_frame live size ix value hit m o
  have index : operand t 64 q = some j := by
    have same : t.frame.get (.reg q) = s.frame.get (.reg q) := frame _ (by nofun)
    simp only [operand,word,same] at jx ⊢
    exact jx
  have raw : storeByte a i v j < 2^w := by
    by_cases same : j = i
    · rw [same,load_store_same]; exact (operand_iff.mp value).2
    · rw [load_store_other _ _ _ _ same]; exact small same
  have read : load = .tick (.run (write t d (storeByte a i v j))) m := by
    unfold load
    rw [load_step now index (fun _ => raw)]
    simp only [arrayView,accessResult,indexCase,permits,ite_true,inside,t]
  exact ⟨step,fun same => by rw [read,same,load_store_same],
    fun ne => by rw [read,load_store_other _ _ _ _ ne]⟩

-- Refusal is a closed stop, including for a forged guard. A violated
-- IndexMax can still report a gap first, never a successful successor.
def Refused (s : State) (m : Memory) (c : Check) :=
  ¬ Precondition c s m ∧ ∀ o b, checked s m o c b = finish s m .unsupported ∨
    (∃ max, b = .indexMax max ∧ checked s m o c b = finish s m (.proofGap o))

theorem access_invalid (kind : c matches .load .. | .store ..) (bad : c.eval s m = none) :
    Refused s m c := by
  refine ⟨by simp [Precondition,bad],?_⟩
  have fail (o b) : checked.resolve s m o c b = finish s m .unsupported := by
    cases c <;> first | contradiction | simp only [checked.resolve,bad]
  intro o b
  cases b with
  | checked | proved => exact .inl (fail ..)
  | indexMax max =>
    have allowed : c.rejectsMax = false := by cases c <;> first | rfl | contradiction
    by_cases h : (c.index s).any (max < ·)
    · exact .inr ⟨max,rfl,by simp [checked,allowed,h]⟩
    · exact .inl (by simp [checked,allowed,h,fail])

theorem immutable_store {s : State} (live : s.frame.get (.slot slot) = some (.slice w xs))
    (m : Memory) (r src : Nat) (shape : Shape) :
    Refused s m (.store slot r src shape) := by
  apply access_invalid (by rfl)
  simp [Check.eval,view,live,Option.bind_eq_some_iff]

theorem shape_invalid (bad : view s m slot (some shape) = none) (d r src : Nat)
    (p : Code) (mode : Mode) :
    Refused s m (.load d slot r shape) ∧ Refused s m (.store slot r src shape) ∧
      execute p mode s m {action := .length d slot (some shape)} = finish s m .unsupported := by
  refine ⟨access_invalid (by rfl) ?_,access_invalid (by rfl) ?_,?_⟩
  all_goals simp [execute,Check.eval,bad]

theorem index_invalid (read : word s r = some i) (bad : 2^64 ≤ i) (m : Memory)
    (d slot src : Nat) (shape : Shape) :
    Refused s m (.load d slot r shape) ∧ Refused s m (.store slot r src shape) := by
  have ix : operand s 64 r = none := by simp [operand,read,guard]; exact bad
  refine ⟨access_invalid (by rfl) ?_,access_invalid (by rfl) ?_⟩ <;> simp [Check.eval,ix]

theorem source_invalid (read : word s src = some v) (bad : 2^shape.width ≤ v) (m : Memory)
    (slot r : Nat) : Refused s m (.store slot r src shape) := by
  have value : operand s shape.width src = none := by simp [operand,read,guard]; exact bad
  exact access_invalid (by rfl) (by simp [Check.eval,value])

theorem element_invalid (live : view s m slot (some shape) = some a)
    (ix : operand s 64 r = some i) (hit : i < a.size) (bad : 2^shape.width ≤ a.read i)
    (d : Nat) : Refused s m (.load d slot r shape) := by
  apply access_invalid (by rfl)
  simp [Check.eval,live,ix,readAt,hit,guard,Nat.not_lt.mpr bad]

namespace V31

variable {l : Layout} {p : Place}

theorem immutable_refused (ro : l.immutableWrite p = true) (own : Option Ownership) (src : Nat) :
    project l own (.StorePlace p src) = none := by
  change storeOp l own p src = none
  delta storeOp
  rw [ro]
  rfl

-- No borrowed root can be overwritten, regardless of its type. Only a
-- path through a reference can request a write to a different location.
theorem borrowed_write (kind : nth l.slotKinds p.slot = some 4)
    (own : Option Ownership) (src : Nat) (payload : List Nat) :
    l.immutableWrite p = !p.derefs ∧ project l own (.StorePlace p src) = none ∧
    fieldOp l p src false = none ∧ rowAction l own (.StorePlace p src) payload =
      if p.derefs then plainOp (.effect payload) else none := by
  have ro : l.immutableWrite p = !p.derefs := by rw [Layout.immutableWrite,ite_eq_left kind]
  have skip : project l own (.StorePlace p src) = none := by
    change storeOp l own p src = none
    delta storeOp
    rw [ro]
    cases p.derefs <;> rfl
  refine ⟨ro,skip,?_,?_⟩
  · delta fieldOp; rw [kind]; rfl
  · delta rowAction rowPermitted
    dsimp only
    rw [ro,skip]
    cases p.derefs <;> rfl

theorem slice_binding (ty : l.slot slot = some (.slice elem))
    (binding : nth l.slotKinds slot ≠ some 4) (localSlot : nth l.slotKinds slot ≠ some 5)
    (source : nth l.slots slot = nth l.regs src) :
    l.immutableWrite ⟨slot,[]⟩ = false ∧
    project l none (.StorePlace ⟨slot,[]⟩ src) = plainOp (.copy (.slot slot) (.reg src) false) ∧
    ∀ q path, l.immutableWrite ⟨slot,q::path⟩ = true := by
  have localSeq : l.inout slot = false := decide_eq_false localSlot
  have denied (path : List Projection) : l.immutableWrite ⟨slot,path⟩ = !path.isEmpty := by
    delta Layout.immutableWrite
    dsimp only
    rw [ite_eq_right binding,localSeq,ty]
    rfl
  refine ⟨denied [],?_,fun q path => denied (q::path)⟩
  change storeOp l none ⟨slot,[]⟩ src = _
  delta storeOp
  dsimp only
  rw [denied,localSeq,source,show Place.derefs ⟨slot,[]⟩ = false from rfl]
  simp [ty]
  rfl

-- Only an indexed store can update a loan. Whole bindings and fields
-- must retain the possibility of changing the caller's storage.
theorem inout_store (kind : nth l.slotKinds p.slot = some 5) (other : p.singleIndex = false)
    (own : Option Ownership) (r : Nat) (payload : List Nat) :
    l.immutableWrite p = false ∧ project l own (.StorePlace p r) = none ∧
    fieldOp l p r false = none ∧ rowAction l own (.StorePlace p r) payload = plainOp (.effect payload) := by
  have shared : l.inout p.slot = true := decide_eq_true kind
  have allowed : l.immutableWrite p = false := by
    delta Layout.immutableWrite
    rw [kind,shared]; rfl
  have skip : project l own (.StorePlace p r) = none := by
    change storeOp l own p r = none
    delta storeOp
    rw [allowed,shared,other]
    cases p.derefs <;> rfl
  refine ⟨allowed,skip,?_,?_⟩
  · delta fieldOp; rw [shared,kind]; rfl
  · delta rowAction rowPermitted; dsimp only; rw [skip,allowed]; rfl

theorem inout_open (kind : nth l.slotKinds p.slot = some 5)
    (whole : p.path = []) (own : Option Ownership) (r : Nat) (payload : List Nat) :
    l.immutableWrite p = false ∧ project l own (.StorePlace p r) = none ∧
    project l own (.LoadPlace r p) = none ∧
    rowAction l own (.StorePlace p r) payload = plainOp (.effect payload) ∧
    rowAction l own (.LoadPlace r p) payload = plainOp (.effect payload) := by
  have other : p.singleIndex = false := by delta Place.singleIndex; rw [whole]
  obtain ⟨allowed,store,_,write⟩ := inout_store kind other own r payload
  have shared : l.inout p.slot = true := decide_eq_true kind
  have skip : project l own (.LoadPlace r p) = none := by
    change loadOp l own r p = none
    delta loadOp Place.singleIndex Place.fields
    rw [shared,whole]
    rfl
  refine ⟨allowed,store,skip,write,?_⟩
  delta rowAction
  rw [skip]; rfl

theorem Layout.inout_shape {slot : Nat} (kind : nth l.slotKinds slot = some 5) :
    (l.slot slot = some (.slice elem) → l.sequence slot = some (elem,.loan none)) ∧
    (∀ n, l.slot slot = some (.array elem n) → l.sequence slot = some (elem,.loan (some n))) := by
  delta Layout.sequence Layout.inout
  constructor
  · intro ty; rw [ty,kind]; rfl
  · intro n ty; rw [ty,kind]; rfl

theorem fill_decode (source : nth l.regs src = some elem)
    (dest : l.reg d = some (.array elem n)) (ty : l.elementWidth elem true = some width) :
    project l none (.MakeArrayRepeat d elem n src) = plainOp (.fill d n src width) := by
  delta project
  simp [source,dest,ty,guard,plainOp]

theorem length_decode (dest : l.reg d = some (.number ⟨64,false⟩))
    (slotType : l.sequence slot = some (elem,storage)) (ty : l.elementWidth elem true = some w) :
    project l none (.SliceLen d ⟨slot,[]⟩) = plainOp (.length d slot (some ⟨w,storage⟩)) := by
  delta project
  simp [dest,slotType,ty,guard,plainOp]

theorem load_decode (shapeEq : l.indexed slot i.elem i.reg d i.mode = some t)
    (span : Wire.Span) :
    let path := Place.mk slot [.index i]
    let owner := Place.mk slot [.index {i with span}]
    project l (some (.copy d (.root owner))) (.LoadPlace d path) =
      some (.guard (.load d slot i.reg t) i.mode,[span,i.span]) := by
  intro path owner
  change loadOp l (some (.copy d (.root owner))) d path = _
  delta loadOp
  dsimp only [path,owner]
  simp [indexLoad,guard,shapeEq,Place.singleIndex,show Place.fields ⟨slot,[.index i]⟩ = false from rfl]

theorem view_load_decode (readonly : l.inout slot = false)
    (shapeEq : l.indexed slot i.elem i.reg d i.mode (some ty) = some t) (span : Wire.Span) :
    let path := Place.mk slot [.deref ty false,.index i]
    let owner := Place.mk slot [.deref ty false,.index {i with span}]
    project l (some (.copy d (.root owner))) (.LoadPlace d path) =
      some (.guard (.load d slot i.reg t) i.mode,[span,i.span]) := by
  intro path owner
  change loadOp l (some (.copy d (.root owner))) d path = _
  delta loadOp
  dsimp only [path,owner]
  simp [readonly,indexLoad,guard,shapeEq,
    show Place.fields ⟨slot,[.deref ty false,.index i]⟩ = false from rfl]

theorem Layout.wordView_sound {slot : Nat} (ok : l.wordView slot ty = some (elem,storage)) :
    l.slot slot = some (.view ty) ∧ l.inout slot = false ∧
    ((nth l.types ty = some (.slice elem) ∧ storage = .slice none) ∨
      ∃ n, nth l.types ty = some (.array elem n) ∧ storage = .slice (some n)) ∧
    ∃ width, l.elementWidth elem = some width := by
  obtain ⟨role,kind,h⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only [guard] at h
  split at h
  · next valid =>
    refine ⟨valid.1,?_,?_⟩
    · rcases valid.2 with rfl|rfl|rfl <;> simp [inout,kind]
    dsimp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some] at h
    obtain ⟨parent,decl,h⟩ := Option.bind_eq_some_iff.mp h
    cases parent <;> try contradiction
    all_goals
      dsimp only [Option.bind_some] at h
      split at h
      · next sized =>
        cases h
        exact ⟨by first | exact .inl ⟨decl,rfl⟩ | exact .inr ⟨_,decl,rfl⟩,
          Option.isSome_iff_exists.mp sized⟩
      · contradiction
  · contradiction

theorem Layout.floatView_sound {slot : Nat} (ok : l.floatView slot ty = some (elem,storage)) :
    l.slot slot = some (.view ty) ∧ nth l.slotKinds slot = some 4 ∧
    ((nth l.types ty = some (.slice elem) ∧ storage = .slice none) ∨
      ∃ n, nth l.types ty = some (.array elem n) ∧ storage = .slice (some n)) ∧
    ∃ f : FP, nth l.types elem = some (.float f.width) := by
  delta floatView at ok
  rw [guard] at ok
  split at ok
  · next valid =>
    refine ⟨valid.1,valid.2,?_⟩
    dsimp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some] at ok
    obtain ⟨parent,decl,h⟩ := Option.bind_eq_some_iff.mp ok
    cases parent <;> try contradiction
    all_goals
      dsimp only [Option.bind_some] at h
      obtain ⟨kind,kt,h⟩ := Option.bind_eq_some_iff.mp h
      cases kind <;> try contradiction
      dsimp only [guard] at h
      split at h
      · next sized =>
        cases h
        obtain ⟨f,eq⟩ := Option.isSome_iff_exists.mp sized
        rw [FP.ofWidth_iff.mp eq] at kt
        exact ⟨by first | exact .inl ⟨decl,rfl⟩ | exact .inr ⟨_,decl,rfl⟩,f,kt⟩
      · contradiction
  · contradiction

theorem view_length_decode (dest : l.reg d = some (.number ⟨64,false⟩))
    (root : l.sequenceAt slot (some ty) = some (elem,.slice none)) (width : l.elementWidth elem true = some w) :
    project l none (.SliceLen d ⟨slot,[.deref ty false]⟩) =
      plainOp (.length d slot (some ⟨w,.slice none⟩)) := by
  delta project
  simp [guard,dest,root,width,plainOp]

theorem store_decode (rw : l.immutableWrite ⟨slot,[.index i]⟩ = false)
    (shapeEq : l.indexed slot i.elem i.reg src i.mode = some t) :
    project l none (.StorePlace ⟨slot,[.index i]⟩ src) =
      some (.guard (.store slot i.reg src t) i.mode,[i.span]) := by
  change storeOp l none ⟨slot,[.index i]⟩ src = _
  delta storeOp
  dsimp only
  simp [rw,shapeEq,Place.singleIndex,show Place.derefs ⟨slot,[.index i]⟩ = false from rfl]

-- The declaration, both register types and the actual storage kind
-- survive recovery of a float element. Equal widths alone do not suffice.
theorem float_indexed {i : Index} (elem : nth l.types i.elem = some (.float width))
    (ok : l.indexed slot i.elem i.reg v i.mode through = some shape) :
    l.sequenceAt slot through = some (i.elem,shape.storage) ∧ nth l.regs v = some i.elem ∧
      l.reg i.reg = some (.number ⟨64,false⟩) ∧ (i.mode = .checked ∨ i.mode = .proved) ∧
      (width = 32 ∨ width = 64) ∧ shape.width = width := by
  delta Layout.indexed at ok
  obtain ⟨⟨t,storage⟩,root,h⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only [guard] at h
  split at h
  · next valid =>
    obtain ⟨rfl,dst,ix⟩ := valid
    delta Layout.elementWidth at h
    rw [elem] at h
    dsimp only at h
    split at h
    · next size =>
      cases h
      exact ⟨root,dst,ix,of_decide_eq_true size.1,size.2,rfl⟩
    · contradiction
  · contradiction

theorem floatRead_sound {i : Index} (elem : nth l.types i.elem = some (.float width))
    (ok : l.indexed slot i.elem i.reg d i.mode through = some shape)
    (live : view s m slot (some shape) = some a)
    (index : operand s 64 i.reg = some n) (raw : n < a.size → a.read n < 2^width) (o : Origin) :
    (Precondition (.load d slot i.reg shape) s m ↔ n < a.size) ∧
    (n < a.size → checked s m o (.load d slot i.reg shape) i.mode =
      .tick (.run (write s d (a.read n))) m) ∧
    (a.size ≤ n → checked s m o (.load d slot i.reg shape) .checked = finish s m (.trap 3 o) ∧
      checked s m o (.load d slot i.reg shape) .proved = finish s m (.proofGap o)) := by
  obtain ⟨_,_,_,mode,_,eq⟩ := float_indexed elem ok
  rw [← eq] at raw
  refine ⟨(load_iff live index).trans ⟨And.left,fun h => ⟨h,raw h⟩⟩,?_,?_⟩
  · intro h
    rw [load_step live index raw]
    rcases mode with e | e <;> simp [e,accessResult,indexCase,permits,h]
  · intro h
    simp [load_step live index raw,accessResult,indexCase,permits,Nat.not_lt.mpr h]

theorem floatWrite_sound {i : Index} (elem : nth l.types i.elem = some (.float width))
    (ok : l.indexed slot i.elem i.reg src i.mode = some shape)
    (live : view s m slot (some shape) = some a) (writable : a.store = some put)
    (index : operand s 64 i.reg = some n) (value : operand s width src = some v) (o : Origin) :
    let c := Check.store slot i.reg src shape
    v < 2^width ∧ (Precondition c s m ↔ n < a.size) ∧
    (n < a.size → checked s m o c i.mode = .tick (.run (put n v).1) (put n v).2) ∧
    (a.size ≤ n → checked s m o c .checked = finish s m (.trap 3 o) ∧
      checked s m o c .proved = finish s m (.proofGap o)) := by
  intro c
  obtain ⟨_,_,_,mode,_,eq⟩ := float_indexed elem ok
  have size := (operand_iff.mp value).2
  rw [← eq] at value
  have eval : c.eval s m = some (if n < a.size then .ok (put n v) else .error 3) := by
    simp [c,Check.eval,live,writable,index,value]
  refine ⟨size,?_,?_,?_⟩
  · by_cases h : n < a.size <;> simp [Precondition,eval,h]
  · intro h
    rcases mode with e | e <;> simp [checked,checked.resolve,e,eval,h]
  · intro h
    simp [checked,checked.resolve,eval,Nat.not_lt.mpr h]

end V31
end Oath.BIR.Generic
