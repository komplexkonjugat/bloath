import Oath.BIR.Generic.Rows

/- The reader gives unsupported payloads one meaning: an open request
   containing the literal instruction. Only a typed, recovered guard has
   editable fields. In particular a byte that looks like a tag inside
   an opaque payload, an IndexMax or an unmatched transfer is ineligible. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

abbrev Decoded := Option (Action × List Span)

def plainOp (a : Action) : Decoded := some (a,[])

def pureResult (l : Layout) (d : Nat) : Decoded := do
  let t ← l.reg d
  let width := match t with
    | .number t => t.bits
    | .boolean => 1
    | _ => 0
  plainOp (.pureOpaque d width)

def literal (l : Layout) (d : Nat) (k : Kind) (v : Nat) : Decoded := do
  guard (l.reg d = some k)
  match k with
  | .unit => guard (v = 0)
  | .boolean => guard (v < 2)
  | .number t => guard (v < t.modulus)
  | .float w => guard (v < 2^w); return ← pureResult l d
  | _ => none
  plainOp (.literal d v)

def loadConstant (l : Layout) (d id : Nat) : Decoded := do
  let [c] := l.consts.filter (fun row => row.id == id) | none
  guard (nth l.regs d = some c.ty)
  let t ← l.reg d
  match c.value with
  | .literal k v => literal l d k v
  | .data k => guard (k = t); pureResult l d
  | .product n =>
    let .tuple items := t | none
    guard (items.length = n)
    pureResult l d
  | .items n =>
    match t with
    | .array _ size => guard (n = size); pureResult l d
    | .buffer _ | .slice _ => pureResult l d
    | _ => none
  | .unsupported => none

def arithmeticTag : Nat → Option (Arithmetic × Bounds)
  | 0 => some (.add,.checked) | 27 => some (.add,.proved)
  | 1 => some (.sub,.checked) | 28 => some (.sub,.proved)
  | 2 => some (.mul,.checked) | 29 => some (.mul,.proved)
  | 3 => some (.div,.checked) | 30 => some (.div,.proved)
  | 4 => some (.rem,.checked) | 31 => some (.rem,.proved)
  | 12 => some (.shl,.checked) | 32 => some (.shl,.proved)
  | 13 => some (.shr,.checked) | 33 => some (.shr,.proved)
  | _ => none

def unaryOp (l : Layout) (d ty op x : Nat) (span : Span) : Decoded := Id.run do
  if nth l.regs x ≠ some ty ∨ nth l.regs d ≠ some ty then return none
  if op = 3 ∧ nth l.types ty = some .boolean then return plainOp (.complement d 1 x)
  if op = 2 ∧ (nth l.types ty).any (fun k => k matches .float _) then return pureResult l d
  let some (.number t) := nth l.types ty | return none
  if op = 4 then return plainOp (.complement d t.bits x)
  if t.signed ∧ op = 1 then return plainOp (.negWrap d t x)
  if t.signed ∧ (op = 0 ∨ op = 9) then
    let b := if op = 0 then Bounds.checked else .proved
    return some (.guard (.arithmetic d t .neg x x) b,[span])
  return none

-- A comparison produces the same Boolean array that select consumes.
-- No memory operand, lane lookup or checked integer operation is here.
def Layout.mask (l : Layout) (r n : Nat) : Bool :=
  match l.reg r with
  | some (.array t len) => decide (len = n ∧ nth l.types t = some .boolean)
  | _ => false

inductive Lanes where
  | splat (x : Nat)
  | binary (op x y : Nat)
  | select (mask yes no : Nat)
  | reduceAdd (x : Nat)

def Lanes.typed (l : Layout) (d t bits n : Nat) : Lanes → Prop
  | .splat x => l.reg x = some (.float bits) ∧ nth l.regs d = some t
  | .binary op x y => nth l.regs x = some t ∧ nth l.regs y = some t ∧
      ((16 ≤ op ∧ op ≤ 19 ∧ nth l.regs d = some t) ∨ (21 ≤ op ∧ op ≤ 26 ∧ l.mask d n))
  | .select mask yes no => l.mask mask n ∧ nth l.regs yes = some t ∧
      nth l.regs no = some t ∧ nth l.regs d = some t
  | .reduceAdd x => nth l.regs x = some t ∧ l.reg d = some (.float bits)

instance (l d t bits n op) : Decidable (Lanes.typed l d t bits n op) := by
  cases op <;> unfold Lanes.typed <;> infer_instance

-- Division and square root can produce exceptional results. No rounding,
-- comparison, reduction order or NaN encoding is assumed.
inductive FloatOp where
  | divide (ty x y : Nat)
  | widen (src dst x : Nat)
  | math (scalar : Kind) (op x : Nat)
  | lanes (ty bits count : Nat) (op : Lanes)

def FloatOp.typed (l : Layout) (d : Nat) : FloatOp → Prop
  | .divide t x y => nth l.regs x = some t ∧ nth l.regs y = some t ∧ nth l.regs d = some t ∧
      (nth l.types t = some (.float 32) ∨ nth l.types t = some (.float 64))
  | .widen a b x => nth l.regs x = some a ∧ nth l.regs d = some b ∧
      nth l.types a = some (.float 32) ∧ nth l.types b = some (.float 64)
  | .math t op x => (t = .float 32 ∨ t = .float 64) ∧ op < 5 ∧
      l.reg x = some t ∧ l.reg d = some t
  | .lanes t bits n op => nth l.types t = some (.floatLanes bits n) ∧
      (bits = 32 ∨ bits = 64) ∧ 0 < n ∧ n ≤ 64 ∧ op.typed l d t bits n

instance (l d op) : Decidable (FloatOp.typed l d op) := by
  cases op <;> unfold FloatOp.typed <;> infer_instance

def FloatOp.decode (l : Layout) (d : Nat) (op : FloatOp) : Decoded :=
  if op.typed l d then plainOp (.pureOpaque d 0) else none

-- The model admits every bit pattern. Only the destination can change,
-- and the decoder supplies no editable span.
theorem FloatOp.sound (ok : FloatOp.decode l d op = some (a,fields))
    (hit : fetch p (point s) = some i) (act : i.action = a) (w : World) :
    op.typed l d ∧ fields = [] ∧
    (∀ j, Step (dispatch p) (.run s,w) j ↔ ∃ v, (.run (s.write (.reg d) v),w) = j) ∧
    ∀ v, (s.write (.reg d) v).saved = s.saved ∧
      ∀ y, y ≠ .reg d → (s.write (.reg d) v).frame.get y = s.frame.get y := by
  unfold FloatOp.decode at ok
  split at ok
  · next valid =>
    cases ok
    have h : dispatch p (.run s,w) = Packets.Op.assign (.reg d) 0 := by
      simp only [dispatch,hit,execute,act]; rfl
    exact ⟨valid,rfl,fun _ => assign_iff h,fun v => ⟨rfl,fun y ne => (assign_frame s _ y v ne).1⟩⟩
  · contradiction

def Lanes.decode (l : Layout) (d t : Nat) (op : Lanes) : Decoded :=
  match nth l.types t with
  | some (.floatLanes bits n) => FloatOp.decode l d (.lanes t bits n op)
  | _ => none

theorem Lanes.adequate (ok : Lanes.decode l d t op = some (a,fields))
    (hit : fetch p (point s) = some i) (act : i.action = a) (w : World) :
    (∃ bits n, nth l.types t = some (.floatLanes bits n) ∧
      (bits = 32 ∨ bits = 64) ∧ 0 < n ∧ n ≤ 64 ∧ op.typed l d t bits n) ∧
    fields = [] ∧ ∀ result, Step (dispatch p) (.run s,w) (.run (s.write (.reg d) result),w) := by
  unfold Lanes.decode at ok
  split at ok
  · next bits n _ =>
    obtain ⟨typed,empty,step,_⟩ := FloatOp.sound ok hit act w
    exact ⟨⟨bits,n,typed⟩,empty,fun v => (step _).mpr ⟨v,rfl⟩⟩
  · contradiction

def binaryOp (l : Layout) (d ty op x y : Nat) (span : Span) : Decoded := Id.run do
  if op = 19 then return FloatOp.decode l d (.divide ty x y)
  if nth l.regs x ≠ some ty ∨ nth l.regs y ≠ some ty then return none
  if let some (.float _) := nth l.types ty then
    if 21 ≤ op ∧ op ≤ 26 ∧ l.reg d = some .boolean then return pureResult l d
    if 16 ≤ op ∧ op ≤ 18 ∧ nth l.regs d = some ty then return pureResult l d
    return none
  let some (.number t) := nth l.types ty | return none
  if 21 ≤ op ∧ op ≤ 26 then
    if (nth l.regs d).bind (nth l.types) = some .boolean then
      return plainOp (.binary d t op x y)
    return none
  if nth l.regs d ≠ some ty then return none
  if let some (a,b) := arithmeticTag op then
    return some (.guard (.arithmetic d t a x y) b,[span])
  if op matches 5 | 6 | 7 | 9 | 10 | 11 | 34 | 35 then return plainOp (.binary d t op x y)
  return none

-- Integer casts retain their word semantics. Conversion to f32 or f64
-- can round, so only a fresh, uninterpreted destination is available.
def castResult (l : Layout) (d a b k x : Nat) : Decoded :=
  if nth l.regs x = some a ∧ nth l.regs d = some b then
    match nth l.types a, nth l.types b with
    | some (.number t),some (.number u) =>
      if (k = 0 ∧ t.signed ∧ t.bits < u.bits) ∨ (k = 1 ∧ !t.signed ∧ t.bits < u.bits) ∨
          (k = 2 ∧ u.bits < t.bits) ∨ (k = 9 ∧ t.bits = u.bits) then
        plainOp (.cast d t u x)
      else none
    | some (.number t),some (.float w) =>
      if t.bits ≤ 64 ∧ (w = 32 ∨ w = 64) ∧ ((k = 3 ∧ t.signed) ∨ (k = 4 ∧ !t.signed)) then
        plainOp (.pureOpaque d 0)
      else none
    | _,_ => none
  else none

-- A bitcast can transport every encoding unchanged. Only the unsigned
-- destination has a word bound, independent of all facts about the source.
def bitKind (bits : Nat) (word : Bool) : Kind :=
  if word then .number ⟨bits,false⟩ else .float bits

def floatBits (l : Layout) (d a b x bits : Nat) (toWord : Bool) : Decoded :=
  if (bits = 32 ∨ bits = 64) ∧ nth l.regs x = some a ∧ nth l.regs d = some b ∧
      nth l.types a = some (bitKind bits !toWord) ∧ nth l.types b = some (bitKind bits toWord) then
    plainOp (.pureOpaque d (if toWord then bits else 0))
  else none

theorem floatBits_adequate {bits : Nat} (ok : floatBits l d a b x bits toWord = some (op,fields))
    (hit : fetch p (point s) = some i) (act : i.action = op) (w : World) :
    (bits = 32 ∨ bits = 64) ∧ nth l.regs x = some a ∧ nth l.regs d = some b ∧
    nth l.types a = some (bitKind bits !toWord) ∧ nth l.types b = some (bitKind bits toWord) ∧
    fields = [] ∧
    (∀ n, n < 2^bits → Step (dispatch p) (.run s,w) (.run (write s d n),w)) ∧
    ∀ j, Step (dispatch p) (.run s,w) j ↔
      ∃ v, (.run (s.write (.reg d) (Packets.result (if toWord then bits else 0) v)),w) = j := by
  unfold floatBits at ok
  split at ok
  · next typed =>
    cases ok
    obtain ⟨width,src,dst,fromTy,toTy⟩ := typed
    have h : dispatch p (.run s,w) = Packets.Op.assign (.reg d) (if toWord then bits else 0) := by
      simp only [dispatch,hit,execute,act]; rfl
    refine ⟨width,src,dst,fromTy,toTy,rfl,?_,fun _ => assign_iff h⟩
    intro n lt
    apply (assign_iff h).mpr
    refine ⟨.word n,?_⟩
    cases toWord
    · rfl
    · rcases width with rfl | rfl <;>
        exact congrArg (fun v => (Control.run (write s d v),w)) (Nat.mod_eq_of_lt lt)
  · contradiction

def castOp (l : Layout) (d a b k x : Nat) : Decoded := Id.run do
  if k = 7 then return FloatOp.decode l d (.widen a b x)
  if k = 9 then
    if let some (.float w) := nth l.types a then return floatBits l d a b x w true
    if let some (.float w) := nth l.types b then return floatBits l d a b x w false
  return castResult l d a b k x

-- 2^127 is finite in both formats. Even the magnitude of the most
-- negative signed input fits below it. No exact rounding law is assumed.
theorem floatCast_range {t : Integer} (size : t.bits ≤ 64) (raw : n < t.modulus) :
    (t.value n).natAbs < 2^127 := by
  have limit : t.modulus < 2^127 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 2 > 0) size) (by decide)
  unfold Integer.value
  split
  · rw [← Int.natAbs_neg,Int.neg_sub,← Int.ofNat_sub (Nat.le_of_lt raw),Int.natAbs_natCast]
    exact Nat.lt_of_le_of_lt (Nat.sub_le ..) limit
  · rw [Int.natAbs_natCast]
    exact Nat.lt_trans raw limit

theorem floatCast_checked (ok : castResult l d a b k x = some (.pureOpaque dst width,fields)) :
    dst = d ∧ width = 0 ∧ fields = [] ∧ nth l.regs x = some a ∧ nth l.regs d = some b ∧
      ∃ t w, nth l.types a = some (.number t) ∧ nth l.types b = some (.float w) ∧
        (w = 32 ∨ w = 64) ∧ ((k = 3 ∧ t.signed) ∨ (k = 4 ∧ !t.signed)) ∧
        ∀ n, n < t.modulus → (t.value n).natAbs < 2^127 := by
  unfold castResult at ok
  split at ok
  · next regs =>
    split at ok
    · split at ok <;> cases ok
    · next t w src dest =>
      split at ok
      · next good =>
        cases ok
        exact ⟨rfl,rfl,rfl,regs.1,regs.2,t,w,src,dest,good.2.1,good.2.2,
          fun _ => floatCast_range good.1⟩
      · contradiction
    · contradiction
  · contradiction

-- Every possible conversion result is admitted. Every step preserves
-- the world, the caller and every location except this destination.
theorem floatCast_frame (ok : castResult l d a b k x = some (.pureOpaque dst width,fields))
    (hit : fetch p (point s) = some i) (op : i.action = .pureOpaque dst width) (w : World) :
    (∀ j, Step (dispatch p) (.run s,w) j ↔ ∃ v, (.run (s.write (.reg d) v),w) = j) ∧
      ∀ v, (s.write (.reg d) v).saved = s.saved ∧
        ∀ y, y ≠ .reg d → (s.write (.reg d) v).frame.get y = s.frame.get y := by
  obtain ⟨rfl,rfl,_⟩ := floatCast_checked ok
  have h : dispatch p (.run s,w) = Packets.Op.assign (.reg dst) 0 := by
    simp only [dispatch,hit,execute,op]; rfl
  exact ⟨fun _ => assign_iff h,fun v => ⟨rfl,fun y ne => (assign_frame s _ y v ne).1⟩⟩

def Layout.borrowPayload (l : Layout) (t : Nat) : Option BorrowType :=
  match nth l.types t with
  | some .text => some (.text t)
  | some (.record id) => do
    let fields ← l.records.lookup id
    guard (fields.all fun k => (nth l.types k).any
      (fun ty => ty matches .text | .number _ | .float _ | .boolean))
    return .record t fields.length
  | _ => none

-- A loan supplies words from the shared heap. Object payloads live only
-- in owned buffers; an inout object read must remain an interaction.
def Layout.bufferType (l : Layout) (elem : Nat) (shared := false) : Option BufferType := do
  if let some w := l.elementWidth elem true then return .word w
  guard (!shared)
  return .object (← l.borrowPayload elem)

def fieldOp (l : Layout) (p : Place) (v : Nat) (load : Bool) : Decoded := do
  guard (load ∨ (nth l.slotKinds p.slot ≠ some 4 ∧ !l.inout p.slot))
  guard (p.fields && (l.slot p.slot).isSome)
  let some (.field _ ty) := p.path.getLast? | none
  guard (nth l.regs v = some ty)
  -- Stock Blood reads the field before accessing the same place. Resolve
  -- the root again at the actual access, even if the earlier read succeeded.
  if l.bufferRoot p.slot then
    let elem ← l.bufferElem p
    if load then
      let shared := l.inout p.slot
      return (.bufField v p.slot (← l.bufferType elem shared) shared,[])
  if load then pureResult l v else
    guard (!l.compactStore p)
    plainOp (.pureStore p.slot)

-- A copied scalar slice element is a word of raw bits. The index and
-- the selected pattern must fit their respective register widths.
def floatRead (l : Layout) (slot d : Nat) (i : Index) : Bool :=
  decide (l.slot slot = some (.slice i.elem) ∧ nth l.regs d = some i.elem ∧
    l.reg i.reg = some (.number ⟨64,false⟩) ∧ (i.mode = .checked ∨ i.mode = .proved) ∧
    (nth l.types i.elem = some (.float 32) ∨ nth l.types i.elem = some (.float 64)))

theorem floatRead_sound (ok : floatRead l slot d i = true)
    (elem : nth l.types i.elem = some (.float width))
    (live : view s m slot (some ⟨width,.slice none⟩) = some a)
    (index : operand s 64 i.reg = some n) (raw : n < a.size → a.read n < 2^width) (o : Origin) :
    l.slot slot = some (.slice i.elem) ∧ nth l.regs d = some i.elem ∧
    l.reg i.reg = some (.number ⟨64,false⟩) ∧
    (width = 32 ∨ width = 64) ∧
    (Precondition (.load d slot i.reg ⟨width,.slice none⟩) s m ↔ n < a.size) ∧
    (n < a.size → checked s m o (.load d slot i.reg ⟨width,.slice none⟩) i.mode =
      .tick (.run (write s d (a.read n))) m) ∧
    (a.size ≤ n → checked s m o (.load d slot i.reg ⟨width,.slice none⟩) .checked = finish s m (.trap 3 o) ∧
      checked s m o (.load d slot i.reg ⟨width,.slice none⟩) .proved = finish s m (.proofGap o)) := by
  unfold floatRead at ok
  obtain ⟨root,dest,ix,mode,sizes⟩ := of_decide_eq_true ok
  refine ⟨root,dest,ix,by simpa [elem] using sizes,?_,?_,?_⟩
  · by_cases h : n < a.size
    · simp [Precondition,Check.eval,live,index,readAt,guard,h,raw h]
    · simp [Precondition,Check.eval,live,index,readAt,h]
  · intro h
    rcases mode with eq | eq <;> simp [eq,checked,checked.resolve,Check.eval,live,index,readAt,guard,h,raw h]
  · intro h
    simp [checked,checked.resolve,Check.eval,live,index,readAt,Nat.not_lt.mpr h]

-- A Read has a loan id after its ownership place. Compare the actual
-- projections, ignoring only the distinct byte positions of their tags.
def borrowedRead (l : Layout) (d slot t u : Nat) (i j : Index) : Decoded :=
  match l.slot slot,l.borrowPayload i.elem with
  | some (.record id),some ty =>
    if t = u ∧ i.reg = j.reg ∧ i.elem = j.elem ∧ i.mode = .proved ∧ j.mode = .proved ∧
        l.records.lookup id = some [t] ∧ nth l.types t = some (.buffer i.elem) ∧
        nth l.regs d = some i.elem ∧ l.reg i.reg = some (.number ⟨64,false⟩) ∧
        nth l.slotKinds slot ≠ some 5 then
      plainOp (.borrow d slot i.reg ty)
    else none
  | _,_ => none

theorem borrowedRead_adequate (ok : borrowedRead l d slot t u i j = some (op,fields))
    (hit : fetch p (point s) = some inst) (act : inst.action = op) (w : World) :
    (∃ id, l.slot slot = some (.record id) ∧ l.records.lookup id = some [t]) ∧
    t = u ∧ i.reg = j.reg ∧ i.elem = j.elem ∧ i.mode = .proved ∧ j.mode = .proved ∧
    nth l.types t = some (.buffer i.elem) ∧ nth l.regs d = some i.elem ∧
    l.reg i.reg = some (.number ⟨64,false⟩) ∧ nth l.slotKinds slot ≠ some 5 ∧ fields = [] ∧
    ∃ ty, l.borrowPayload i.elem = some ty ∧ op = .borrow d slot i.reg ty ∧
      ∀ n a k, s.frame.get (.slot slot) = some (.buffer (.object ty) n a) → n < 2^64 →
      operand s 64 i.reg = some k → (k < n → ty.accepts (a k)) →
      (k < n → ∀ result, Step (dispatch p) (.run s,w) result ↔
        result = (.run (s.write (.reg d) (a k)),w)) ∧
      (n ≤ k → execute p w.mode s w.memory inst = finish s w.memory (.proofGap inst.origin)) := by
  unfold borrowedRead at ok
  split at ok
  · next id payload root found =>
    split at ok
    · next valid =>
      cases ok
      obtain ⟨ty,reg,elem,b,c,decl,buf,dst,ix,localSlot⟩ := valid
      refine ⟨⟨id,root,decl⟩,ty,reg,elem,b,c,buf,dst,ix,localSlot,rfl,payload,found,rfl,?_⟩
      intro n a k live size index typed
      obtain ⟨step,gap,_⟩ := borrow_frame hit act w live size index typed
      exact ⟨step,gap⟩
    · contradiction
  · contradiction

-- A field read requires the same place in both copies of the row.
def fieldSource (d : Nat) (p : Place) : Option Ownership → Bool
  | some (.copy dst (.root q)) | some (.read dst (.root q) _) =>
    decide (dst = d ∧ p.slot = q.slot ∧ p.path = q.path)
  | _ => false

def loadOp (l : Layout) (own : Option Ownership) (d : Nat) (p : Place) : Decoded := Id.run do
  if l.inout p.slot && !(p.singleIndex || (p.fields && l.bufferRoot p.slot)) then return none
  if p.fields then return if fieldSource d p own then fieldOp l p d true else none
  let some (.copy dst (.root q)) := own | do
    let some (.read dst (.root q) _) := own | return none
    if dst ≠ d ∨ p.slot ≠ q.slot then return none
    if let [.field 0 t,.index i] := p.path then
      let [.field 0 u,.index j] := q.path | return none
      return borrowedRead l d p.slot t u i j
    if p.path ≠ q.path then return none
    if p.path.isEmpty then return plainOp (.copy (.reg d) (.slot p.slot) false)
    if let [.variant tag field ty] := p.path then
      let some (.enumeration decl) := l.slot p.slot | return none
      let some layout := l.enums.lookup decl | return none
      let some fields := nth layout.variants tag | return none
      let some (.pureOpaque _ width,_) := pureResult l d | return none
      if nth fields field ≠ some ty ∨ nth l.regs d ≠ some ty then return none
      return plainOp (.variantRead d width decl p.slot tag field [])
    return none
  if dst ≠ d ∨ p.slot ≠ q.slot then return none
  match p.path,q.path with
  | [],[] => return plainOp (.copy (.reg d) (.slot p.slot) false)
  | [.index i],[.index j] =>
    let some shape := l.indexed p.slot i.elem i.reg d (floatRead l p.slot d i) | return none
    if i.reg = j.reg ∧ i.elem = j.elem ∧ i.mode = j.mode then
      return some (.guard (.load d p.slot i.reg shape) i.mode,[j.span,i.span])
    return none
  | _,_ => return none

def storeOp (l : Layout) (own : Option Ownership) (p : Place) (v : Nat) : Decoded := Id.run do
  if l.immutableWrite p then return none
  if p.derefs || (l.inout p.slot && !p.singleIndex) then return none
  if own.isSome then
    match own with
    | some (.fill (.root q) src) | some (.replace (.root q) src) =>
      if src.kind = 0 ∨ src.reg ≠ v ∨ p.slot ≠ q.slot ∨ p.path ≠ q.path then return none
    | _ => return none
  match p.path with
  | [] =>
    if nth l.slots p.slot ≠ nth l.regs v then return none
    let consume := match own with
      | some (.fill _ u) | some (.replace _ u) => decide (u.kind = 1)
      | _ => false
    return plainOp (.copy (.slot p.slot) (.reg v) consume)
  | [.index i] =>
    if own.isSome then return none
    let some shape := l.indexed p.slot i.elem i.reg v | return none
    return some (.guard (.store p.slot i.reg v shape) i.mode,[i.span])
  | _ => return fieldOp l p v false

-- Nested buffers have no slot of their own in the machine. Reading one
-- length must allow every u64, independently of any other field or read.
def recordLength (l : Layout) (d : Nat) (p : Place) : Decoded :=
  if 2 ≤ p.path.length ∧ l.reg d = some (.number ⟨64,false⟩) ∧
      l.recordBuffer (l.slot p.slot) p.path then plainOp (.pureOpaque d 64) else none

theorem recordLength_sound (ok : recordLength l d q = some (a,fields))
    (hit : fetch p (point s) = some i) (act : i.action = a) (w : World) :
    2 ≤ q.path.length ∧ BufferPath l (l.slot q.slot) q.path ∧
    l.reg d = some (.number ⟨64,false⟩) ∧ fields = [] ∧
    (∀ j, Step (dispatch p) (.run s,w) j ↔ ∃ n, n < 2^64 ∧ (.run (write s d n),w) = j) ∧
    ∀ n, (write s d n).saved = s.saved ∧
      ∀ y, y ≠ .reg d → (write s d n).frame.get y = s.frame.get y := by
  unfold recordLength at ok
  split at ok
  · next valid =>
    cases ok
    have h : dispatch p (.run s,w) = Packets.Op.assign (.reg d) 64 := by
      simp only [dispatch,hit,execute,act]; rfl
    refine ⟨valid.1,Layout.recordBuffer_sound valid.2.2,valid.2.1,rfl,?_,
      fun n => ⟨rfl,fun y ne => (assign_frame s _ y _ ne).1⟩⟩
    intro j
    rw [assign_iff h]
    constructor
    · rintro ⟨v,rfl⟩
      cases v with
      | word n => exact ⟨n % 2^64,Nat.mod_lt _ (by decide),rfl⟩
      | _ => exact ⟨0,by decide,rfl⟩
    · rintro ⟨n,lt,rfl⟩
      refine ⟨.word n,?_⟩
      change (Control.run (write s d (n % 2^64)),w) = _
      rw [Nat.mod_eq_of_lt lt]
  · contradiction

def bufferAccess (l : Layout) (q : Place) (idx v : Nat) (load take : Bool)
    (mode : Bounds) (span : Span) : Decoded := Id.run do
  let some elem := l.bufferElem q | return none
  if take ∨ (mode matches .indexMax _) ∨ nth l.regs v ≠ some elem ∨
       l.reg idx ≠ some (.number ⟨64,false⟩) then return none
  let some w := l.elementWidth elem | return none
  if !load && decide (nth l.slotKinds q.slot = some 4) then return none
  let shared := l.inout q.slot
  let c := if load then Check.bufGet v q.slot idx w shared else .bufSet q.slot idx v w shared
  return some (.guard c mode,[span])

def makeRecord (l : Layout) (d id : Nat) (args : List Nat) : Decoded := do
  guard (!l.compact.contains id)
  if let some [ty] := l.records.lookup id then
    if nth l.types ty matches some (.buffer _) then
      let [src] := args | none
      guard (l.reg d = some (.record id) ∧ nth l.regs src = some ty)
      return (.copy (.reg d) (.reg src) true,[])
  pureResult l d

-- Only this projection loses information. Unmodeled operations, modes
-- and transfers still have their full typed payload in the source row.
def project (l : Layout) (own : Option Ownership) : Operation → Decoded
  | .Const d .unit => literal l d .unit 0
  | .Const d (.boolean b) => literal l d .boolean b.toNat
  | .Const d (.scalar k v) => literal l d k v
  | .Copy d x => do
    let some (.reg a b) := own | none
    guard (d = a ∧ x = b.reg ∧ b.kind ≠ 1)
    plainOp (.copy (.reg d) (.reg x) false)
  | .Unary d t (k,s) x => unaryOp l d t k x s
  | .Binary d t (k,s) x y => binaryOp l d t k x y s
  | .Cast d a b k x => castOp l d a b k x
  | .MathUnary d t k x => FloatOp.decode l d (.math t k x)
  | .LaneBinary d t k x y => Lanes.decode l d t (.binary k x y)
  | .LaneSplat d t x => Lanes.decode l d t (.splat x)
  | .LaneOp (some d) t 4 [mask,x,y] none .proved => Lanes.decode l d t (.select mask x y)
  | .LaneOp (some d) t 10 [x] none .proved => Lanes.decode l d t (.reduceAdd x)
  | .LoadConstDef d id => loadConstant l d id
  | .MakeStruct d id args => makeRecord l d id args
  | .MakeEnum d id _ _ =>
    if l.compact.contains id then none else pureResult l d
  | .MakeTuple d .. | .ExtractField d .. | .ExtractEnumField d .. | .StrConst d .. | .StrEq d .. =>
    pureResult l d
  | .MakeArrayRepeat d elem n src => do
    guard (nth l.regs src = some elem ∧ l.reg d = some (.array elem n))
    plainOp (.fill d n src (← l.elementWidth elem))
  | .ExtractEnumTag d decl src => do
    let .number t ← l.reg d | none
    guard (!t.signed && l.reg src == some (.enumeration decl))
    plainOp (.enumTag d t.bits decl src)
  | .LoadPlace d p => loadOp l own d p
  | .StorePlace p v => storeOp l own p v
  | .DropSlot s => do
    guard (l.drops.contains s && (l.slot s).isSome)
    match own with
    | none => plainOp (.drop s)
    | some (.drop (.root ⟨t,[]⟩) _ none) => if s = t then plainOp (.drop s) else none
    | _ => none
  | .TakeSlot d s => do
    let some (.take a (.root ⟨b,[]⟩)) := own | none
    guard (d = a ∧ s = b ∧ nth l.regs d = nth l.slots s ∧ (l.slot s).isSome ∧
      nth l.slotKinds s ≠ some 4 ∧ nth l.slotKinds s ≠ some 5)
    plainOp (.copy (.reg d) (.slot s) true)
  | .StrLen d src => do
    guard (l.reg d = some (.number ⟨64,false⟩))
    if l.reg src = some .text then plainOp (.strLen d src) else pureResult l d
  | .StrByte d src ix (b,s) => do
    guard (l.reg d = some (.number ⟨8,false⟩) ∧ l.reg src = some .text ∧
      l.reg ix = some (.number ⟨64,false⟩) ∧ !(b matches .indexMax _))
    return (.guard (.strByte d src ix) b,[s])
  | .BufNew d ty => do
    guard (l.reg d = some (.buffer ty))
    plainOp (.empty d (← l.bufferType ty))
  | .BufLen d (.place p) => do
    if let some elem := l.bufferElem p then
      guard (l.reg d = some (.number ⟨64,false⟩))
      let shared := l.inout p.slot
      plainOp (.bufLen d p.slot (← l.bufferType elem shared) shared)
    else recordLength l d p
  | .BufGet d (.place p) i (b,s) take => bufferAccess l p i d true take b s
  | .BufSet p i v (b,s) take => bufferAccess l p i v false take b s
  | .SliceLen d p => do
    guard (p.path.isEmpty ∧ l.reg d = some (.number ⟨64,false⟩))
    let (elem,storage) ← l.sequence p.slot
    plainOp (.length d p.slot (some ⟨← l.elementWidth elem true,storage⟩))
  | .Call d id args => do
    let (.pureOpaque _ w,_) ← pureResult l d | none
    guard (args.all (Argument.readOnly l))
    plainOp (.direct d w id args.length [])
  | _ => none

structure Row where
  instruction : Instruction
  op : Operation
  ownership : Option Ownership
  bodyStart : Nat
  bodyLen : Nat

-- Invalid writes and buffer IndexMax have no row. A valid operation
-- outside the concrete fragment keeps its full payload as a request.
def rowAction (l : Layout) (own : Option Ownership) (op : Operation) (payload : List Nat) : Decoded := do
  match op with
  | .StorePlace p _ => guard (!l.immutableWrite p)
  | .BufGet _ _ _ (.indexMax _,_) _ | .BufSet _ _ _ (.indexMax _,_) _ => none
  | .BufSet p .. => guard (nth l.slotKinds p.slot ≠ some 4)
  | _ => pure ()
  let decoded := project l own op
  let recognized := match op with
    | .Copy .. | .TakeSlot .. | .LoadPlace .. | .StorePlace .. | .DropSlot .. => decoded
    | _ => if own.isNone then decoded else none
  let (action,fields) := recognized.getD (.effect payload,[])
  let action := match action with
    | .direct d w id n _ => Action.direct d w id n payload
    | .variantRead d w id slot k field _ => Action.variantRead d w id slot k field payload
    | other => other
  return (action,fields)

def instruction (l : Layout) (ids : Locals) : Read Row := do
  let bytes ← get
  let first := l.stop - bytes.length
  let own ← opt (ownershipAt ids l.stop)
  let origin ← opt uint
  let some code := nth table (← byte) | failure
  let op ← operands ids l.stop code
  let stop ← position l.stop
  let some (action,fields) := rowAction l own op (bytes.take (stop-first)) | failure
  return ⟨⟨action,origin,l.frame,first,stop,fields⟩,op,own,← u64,← u64⟩

theorem instruction_action (ok : (instruction l ids).run bytes = some (r,rest)) :
    rowAction l r.ownership r.op (bytes.take (r.instruction.stop - r.instruction.first)) =
      some (r.instruction.action,r.instruction.fields) := by
  simp only [instruction,StateT.run_bind,StateT.run_get,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨own,a⟩,_,⟨origin,b⟩,_,⟨tag,c⟩,_,ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨op,d⟩,_,⟨stop,e⟩,_,ok⟩ := ok
    dsimp only at ok
    split at ok
    · simp only [StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,
        Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,eq⟩ := ok
      cases eq
      assumption
    · contradiction
  · contradiction

def endBlock (l : Layout) (blocks : Nat) : Read (Terminator × Instruction) := do
  let first ← position l.stop
  let term ← terminator l blocks
  let (action,origin) : Action × Origin := match term with
    | .jump j => (.jump j,none)
    | .branch c y n _ => (.branch c y n,none)
    | .switch x _ cases dest => (.switch x cases dest,none)
    | .ret r o => (.ret r,o)
    | .trap k o => (.trap k,o)
    | .interrupt o => (.interrupt,o)
  return (term,⟨action,origin,l.frame,first,← position l.stop,[]⟩)

end Oath.BIR.Generic.V31
