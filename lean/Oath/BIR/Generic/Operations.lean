import Oath.BIR.Generic.Operands

/- The reader gives unsupported payloads one meaning: an open request
   containing the literal instruction. Only a typed, recovered guard has
   editable fields. In particular a byte that looks like a tag inside
   an opaque payload, an IndexMax or an unmatched transfer is ineligible. -/
namespace Oath.BIR.Generic.V31
open Wire
set_option backward.match.sparseCases false

abbrev Decoded := Option (Action × List Span)

def plainOp (a : Action) : Decoded := some (a,[])
def external (r : Read Unit) : Read Decoded := r *> pure none

def pureResult (l : Layout) (d : Nat) : Decoded := do
  let t ← l.reg d
  let width := match t with
    | .number t => t.bits
    | .boolean => 1
    | _ => 0
  plainOp (.pureOpaque d width)

def dataOp (l : Layout) (tail : Read Unit) : Read Decoded := do
  let d ← uint
  tail
  return pureResult l d

def constructorOp (l : Layout) (variant : Read Unit) : Read Decoded := do
  let d ← uint
  let id ← uint
  variant
  numbers
  if l.compact.contains id then return none
  return pureResult l d

def literal (l : Layout) (d : Nat) (k : Kind) (v : Nat) : Decoded := do
  guard (l.reg d = some k)
  match k with
  | .unit => guard (v = 0)
  | .boolean => guard (v < 2)
  | .number t => guard (v < t.modulus)
  | .float w => guard (v < 2^w); return ← pureResult l d
  | _ => none
  plainOp (.literal d v)

def constant (l : Layout) : Read Decoded := do
  let d ← uint
  match ← tag 3 with
  | 0 => return literal l d .unit 0
  | 1 => return literal l d .boolean (← tag 2)
  | _ => return literal l d (← scalarKind) (← u64)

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

def unaryOp (l : Layout) : Read Decoded := do
  let d ← uint
  let ty ← uint
  let first ← position l.stop
  let op ← tag 10
  let stop ← position l.stop
  let x ← uint
  if nth l.regs x ≠ some ty ∨ nth l.regs d ≠ some ty then return none
  if op = 3 ∧ nth l.types ty = some .boolean then return plainOp (.complement d 1 x)
  if op = 2 ∧ (nth l.types ty).any (fun k => k matches .float _) then return pureResult l d
  let some (.number t) := nth l.types ty | return none
  if op = 4 then return plainOp (.complement d t.bits x)
  if t.signed ∧ (op = 0 ∨ op = 9) then
    let b := if op = 0 then Bounds.checked else .proved
    return some (.guard (.arithmetic d t .neg x x) b,[⟨first,stop,.arithmetic⟩])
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

def laneOp (l : Layout) : Read Decoded := do
  let d ← opt uint
  let t ← uint
  let kind ← tag 22
  let args ← vector uint
  let dest ← opt place
  let b ← bounds
  match d,kind,args,dest,b with
  | some dst,4,[mask,x,y],none,.proved => return Lanes.decode l dst t (.select mask x y)
  | some dst,10,[x],none,.proved => return Lanes.decode l dst t (.reduceAdd x)
  | _,_,_,_,_ => return none

-- Binary and LaneBinary share the same BirBinOp discriminant.
def binOpTag := tag 40

def binaryOp (l : Layout) : Read Decoded := do
  let d ← uint
  let ty ← uint
  let first ← position l.stop
  let op ← binOpTag
  let stop ← position l.stop
  let x ← uint
  let y ← uint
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
    return some (.guard (.arithmetic d t a x y) b,[⟨first,stop,.arithmetic⟩])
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

def castOp (l : Layout) : Read Decoded := do
  let d ← uint
  let a ← uint
  let b ← uint
  let k ← tag 10
  let x ← uint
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

def fieldOp (l : Layout) (p : Place) (v : Nat) (load : Bool) : Decoded := do
  guard (p.fields && (l.slot p.slot).isSome)
  let some (.field _ ty) := p.path.getLast? | none
  guard (nth l.regs v = some ty)
  if load then pureResult l v else
    guard (!l.compactStore p)
    plainOp (.pureStore p.slot)

-- A copied scalar slice element is a word of raw bits. Its contents
-- play no part in the bounds check. Stores retain the old element rule.
def floatRead (l : Layout) (slot d : Nat) (i : Index) : Bool :=
  decide (l.slot slot = some (.slice i.elem) ∧ nth l.regs d = some i.elem ∧
    l.reg i.reg = some (.number ⟨64,false⟩) ∧ (i.mode = .checked ∨ i.mode = .proved) ∧
    (nth l.types i.elem = some (.float 32) ∨ nth l.types i.elem = some (.float 64)))

theorem floatRead_sound (ok : floatRead l slot d i = true)
    (live : view s m slot = some a) (index : word s i.reg = some n) (o : Origin) :
    l.slot slot = some (.slice i.elem) ∧ nth l.regs d = some i.elem ∧
    l.reg i.reg = some (.number ⟨64,false⟩) ∧
    (nth l.types i.elem = some (.float 32) ∨ nth l.types i.elem = some (.float 64)) ∧
    (Precondition (.load d slot i.reg) s m ↔ n < a.size) ∧
    (n < a.size → checked s m o (.load d slot i.reg) i.mode =
      .tick (.run (write s d (a.read n))) m) ∧
    (a.size ≤ n → checked s m o (.load d slot i.reg) .checked = finish s m (.trap 3 o) ∧
      checked s m o (.load d slot i.reg) .proved = finish s m (.proofGap o)) := by
  unfold floatRead at ok
  obtain ⟨root,dest,ix,mode,elem⟩ := of_decide_eq_true ok
  refine ⟨root,dest,ix,elem,?_,?_,?_⟩
  · by_cases h : n < a.size <;> simp [Precondition,Check.eval,live,index,h]
  · intro h
    rcases mode with eq | eq <;> simp [eq,checked,checked.resolve,Check.eval,live,index,h]
  · intro h
    simp [checked,checked.resolve,Check.eval,live,index,Nat.not_lt.mpr h]

def Layout.borrowPayload (l : Layout) (t : Nat) : Bool :=
  match nth l.types t with
  | some .text => true
  | some (.record id) => (l.records.lookup id).any fun fields =>
    fields.all fun k => (nth l.types k).any (fun ty => ty matches .text | .number _ | .float _ | .boolean)
  | _ => false

-- A Read has a loan id after its ownership place. Compare the actual
-- projections, ignoring only the distinct byte positions of their tags.
def borrowedRead (l : Layout) (d slot t u : Nat) (i j : Index) : Decoded :=
  match l.slot slot with
  | some (.record id) =>
    if t = u ∧ i.reg = j.reg ∧ i.elem = j.elem ∧ i.mode = .proved ∧ j.mode = .proved ∧
        l.records.lookup id = some [t] ∧ nth l.types t = some (.buffer i.elem) ∧
        nth l.regs d = some i.elem ∧ l.reg i.reg = some (.number ⟨64,false⟩) ∧ l.borrowPayload i.elem then
      plainOp (.borrow d slot i.reg)
    else none
  | _ => none

theorem borrowedRead_adequate (ok : borrowedRead l d slot t u i j = some (op,fields))
    (hit : fetch p (point s) = some inst) (act : inst.action = op) (w : World)
    (live : s.frame.get (.slot slot) = some (.array n a)) (index : word s i.reg = some k) :
    (∃ id, l.slot slot = some (.record id) ∧ l.records.lookup id = some [t]) ∧
    t = u ∧ i.reg = j.reg ∧ i.elem = j.elem ∧ i.mode = .proved ∧ j.mode = .proved ∧
    nth l.types t = some (.buffer i.elem) ∧ nth l.regs d = some i.elem ∧
    l.reg i.reg = some (.number ⟨64,false⟩) ∧ l.borrowPayload i.elem ∧ fields = [] ∧
    (Precondition (.bufGet d slot i.reg) s w.memory ↔ k < n) ∧
    (k < n → ∀ result, Step (dispatch p) (.run s,w) (.run (s.write (.reg d) result),w)) ∧
    (n ≤ k → execute s w.memory inst = finish s w.memory (.proofGap inst.origin)) := by
  unfold borrowedRead at ok
  split at ok
  · next id root =>
    split at ok
    · next valid =>
      cases ok
      obtain ⟨ty,reg,elem,b,c,decl,buf,dst,ix,payload⟩ := valid
      obtain ⟨bound,step,gap,_⟩ := borrow_frame hit act w live index
      exact ⟨⟨id,root,decl⟩,ty,reg,elem,b,c,buf,dst,ix,payload,rfl,bound,
        fun h v => (step h _).mpr ⟨v,rfl⟩,gap⟩
    · contradiction
  · contradiction

def loadOp (l : Layout) (own : Option Ownership) : Read Decoded := do
  let d ← uint
  let p ← placeAt l.stop .bounds
  let some (.copy dst q) := own | do
    let some (.read dst q) := own | return none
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
    return fieldOp l p d true
  if dst ≠ d ∨ p.slot ≠ q.slot then return none
  match p.path,q.path with
  | [],[] => return plainOp (.copy (.reg d) (.slot p.slot) false)
  | [.index i],[.index j] =>
    if i.reg = j.reg ∧ i.elem = j.elem ∧ i.mode = j.mode ∧
        (l.indexed p.slot i.elem i.reg d || floatRead l p.slot d i) then
      return some (.guard (.load d p.slot i.reg) i.mode,[j.span,i.span])
    return none
  | _,_ => return if p.path = q.path then fieldOp l p d true else none

def storeOp (l : Layout) (own : Option Ownership) : Read Decoded := do
  let p ← placeAt l.stop .bounds
  let v ← uint
  if own.isSome then
    let some (.store q src) := own | return none
    if src ≠ v ∨ p.slot ≠ q.slot ∨ p.path ≠ q.path then return none
  match p.path with
  | [] => return plainOp (.copy (.slot p.slot) (.reg v) false)
  | [.index i] =>
    if own.isNone && l.indexed p.slot i.elem i.reg v then
      return some (.guard (.store p.slot i.reg v) i.mode,[i.span])
    return none
  | _ => return fieldOp l p v false

-- Nested buffers have no slot of their own in the machine. Reading one
-- length must admit every u64, independently of any other field or read.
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

def bufferAccess (l : Layout) (p : Option Place) (idx v : Nat) (load : Bool) : Read Decoded := do
  let first ← position l.stop
  let mode ← bounds
  let stop ← position l.stop
  let take ← tag 2
  let some q := p | return none
  let some elem := l.bufferElem q | return none
  if take ≠ 0 ∨ (mode matches .indexMax _) ∨ nth l.regs v ≠ some elem ∨
      l.reg idx ≠ some (.number ⟨64,false⟩) then return none
  if !(l.reg v).any (fun t => t matches .number _ | .boolean) then return none
  let c := if load then Check.bufGet v q.slot idx else .bufSet q.slot idx v
  return some (.guard c mode,[⟨first,stop,.bounds⟩])

-- Each arm consumes the entire operand row, even when it emits no
-- precise action. Enum discriminants and options have their own bounds.
def operands (l : Layout) (own : Option Ownership) : Op → Read Decoded
  | .Const => constant l
  | .Copy => do
    let d ← uint
    let x ← uint
    if let some (.reg a b) := own then
      if d = a ∧ x = b then return plainOp (.copy (.reg d) (.reg x) false)
    return none
  | .Unary => unaryOp l
  | .Binary => binaryOp l
  | .Cast => castOp l
  | .MathUnary => do
    return FloatOp.decode l (← uint) (.math (← scalarKind) (← tag 5) (← uint))
  | .LaneBinary => do
    return Lanes.decode l (← uint) (← uint) (.binary (← binOpTag) (← uint) (← uint))
  | .LaneSplat => do return Lanes.decode l (← uint) (← uint) (.splat (← uint))
  | .LaneGet => external (ids 4 *> mode)
  | .ContractBegin | .ContractEnd => external (pure ())
  | .UnwindBegin | .UnwindEnd | .MonotonicNs | .WallNs | .TargetLinux | .SiteHere
  | .ArenaSave | .ArenaRestore | .ArenaEmptySlice | .RtFree | .AtomicFence
  | .CurrentTid | .TargetOs | .RtFreeGuarded | .InterruptTake => external (ids 1)
  | .TraceFail => external flag
  | .PerfCounter => external (ids 1 *> skip (tag 5))
  | .LoadConstDef => do return loadConstant l (← uint) (← uint)
  | .QuoteDef | .TestCheck | .StrFromChar | .StrFromUtf8Unchecked
  | .RtAlloc | .RtStateGet | .RtStateSet | .RtTrap | .RtStrParts | .CellLoad
  | .CellStore | .RtJobParts | .RtSlicePtr | .CpuHas => external (ids 2)
  | .HostIo => external (ids 1 *> skip (tag 10) *> numbers *> ids 1 *> maybe)
  | .MakeStruct => constructorOp l (pure ())
  | .MakeEnum => constructorOp l (ids 1)
  | .MakeTuple => dataOp l (ids 1 *> numbers)
  | .MakeFn => external (ids 2 *> numbers)
  | .MakeArrayRepeat => do
    let d ← uint
    let elem ← uint
    let n ← uint
    let src ← uint
    if nth l.regs src = some elem ∧ (nth l.regs d).bind (nth l.types) = some (.array elem n)
        ∧ ((nth l.types elem).any fun t => t matches .number _ | .boolean) then
      return plainOp (.fill d n src)
    return none
  | .ExtractField => dataOp l (ids 2 *> skip u64)
  | .ConstructRec => external (ids 3 *> numbers)
  | .ExtractEnumTag => do
    let d ← uint
    let decl ← uint
    let src ← uint
    let some (.number t) := l.reg d | return none
    if t.signed || l.reg src != some (.enumeration decl) then return none
    return plainOp (.enumTag d t.bits decl src)
  | .StrEq => dataOp l (ids 2)
  | .BlackBox | .StrConcat | .RtLoadU8 | .RtLoadU64
  | .RtStoreU8 | .RtStoreU64 | .RtAtomicLoadU64 | .RtAtomicStoreU64 | .Crc32Ieee =>
    external (ids 3)
  | .ExtractEnumField => dataOp l (ids 2 *> skip u64 *> ids 1)
  | .TakeRec => external (ids 4 *> skip u64)
  | .ReadRecTag => external (ids 2 *> place)
  | .LoadPlace => loadOp l own
  | .StorePlace => storeOp l own
  | .DropSlot => do
    let s ← uint
    if !l.drops.contains s || (l.slot s).isNone then return none
    match own with
    | none => return plainOp (.drop s)
    | some (.drop t) => return if s = t then plainOp (.drop s) else none
    | _ => return none
  | .TakeSlot => do
    let d ← uint
    let s ← uint
    if let some (.take a ⟨b,[]⟩) := own then
      if d = a ∧ s = b then return plainOp (.copy (.reg d) (.slot s) true)
    return none
  | .CheckBounds | .StrPush | .BufPush | .BufTruncate | .BufDropFrom =>
    external (place *> ids 1)
  | .StrConst => dataOp l string
  | .StrLen => do
    let d ← uint
    let src ← uint
    if l.reg d ≠ some (.number ⟨64,false⟩) then return none
    if l.reg src = some .text then return plainOp (.strLen d src)
    return pureResult l d
  | .StrSlice => external (ids 4 *> mode)
  | .StrByte => do
    let d ← uint
    let src ← uint
    let ix ← uint
    let first ← position l.stop
    let b ← bounds
    let stop ← position l.stop
    if l.reg d ≠ some (.number ⟨8,false⟩) ∨ l.reg src ≠ some .text ∨
        l.reg ix ≠ some (.number ⟨64,false⟩) ∨ (b matches .indexMax _) then return none
    return some (.guard (.strByte d src ix) b,[⟨first,stop,.bounds⟩])
  | .BufIntoStr => external (ids 3 *> mode)
  | .LoadLe => external (ids 1 *> flag *> ids 2 *> mode)
  | .StoreLe => external (place *> skip (tag 3) *> ids 2 *> mode)
  | .SliceSub => external (ids 5 *> mode)
  | .BufFilled | .ArenaAllocSlice | .RtMemcmp | .RtAtomicAddI64 | .RtStrFromParts =>
    external (ids 4)
  | .BufNew => do
    let d ← uint
    let ty ← uint
    if l.reg d = some (.buffer ty) then return plainOp (.empty d)
    return none
  | .BufLen => do
    let d ← uint
    let some p ← buffer l.stop | return none
    if (l.bufferElem p).isSome ∧ l.reg d = some (.number ⟨64,false⟩) then
      return plainOp (.length d p.slot)
    return recordLength l d p
  | .BufGet => do
    let d ← uint
    bufferAccess l (← buffer l.stop) (← uint) d true
  | .BufSet => do bufferAccess l (some (← placeAt l.stop .bounds)) (← uint) (← uint) false
  | .BufPop => external (ids 1 *> place *> mode)
  | .BufCopyBytes => external (place *> ids 1 *> maybe *> ids 2 *> mode)
  | .BufGrowU8 => external (place *> ids 2 *> mode)
  | .BufSlice => external (ids 2 *> place *> ids 2 *> flag *> mode)
  | .BufStrView => external (ids 1 *> place *> ids 2 *> mode)
  | .SliceLen => do
    let d ← uint
    let p ← placeAt l.stop .bounds
    if p.path.isEmpty then return plainOp (.length d p.slot)
    return none
  | .Call => do
    let d ← uint
    let id ← uint
    let args ← vector (readArgument l)
    let some (.pureOpaque _ w,_) := pureResult l d | return none
    if !args.all (fun arg => arg) then return none
    return plainOp (.direct d w id args.length [])
  | .MakeStackFn | .CallFn => external (ids 2 *> arguments)
  | .CCall => external (ids 1 *> maybe *> cSignature *> arguments)
  | .RtMemcpy | .RtMemmove => external (ids 5)
  | .AtomicLoad => external (ids 1 *> target *> skip (tag 4) *> ids 1)
  | .AtomicStore => external (target *> ids 1 *> skip (tag 4) *> ids 1)
  | .AtomicRmw => external (ids 1 *> target *> ids 1 *> skip (tag 4) *> skip (tag 6) *> ids 1)
  | .AtomicCmpXchg => external (ids 1 *> target *> ids 2 *> skip (tag 4) *> ids 2)
  | .AtomicAddr | .LendPlace => external (ids 1 *> place)
  | .Park => external (skip (tag 3) *> ids 1 *> maybe)
  | .SwapPlaces => external (place *> place)
  | .VolatileZero => external place
  | .RtSliceFromParts => external (ids 2 *> place *> ids 2)
  | .LaneOp => laneOp l
  | .CryptoSha256Blocks => external (place *> ids 1 *> mode)
  | .RtBufFromParts => external (ids 2 *> skip u64 *> ids 3)
  | .TypeSize => external (ids 2 *> skip layoutQuery)
  | .RtCellAddr => external (ids 2 *> flag)
  | .CryptoAesCtrXor => external (ids 1 *> place *> ids 3 *> mode)
  | .CryptoGhashBlocks => external (ids 1 *> place *> ids 2 *> mode)
  | .CryptoSha512Blocks | .CryptoSha1Blocks => external (ids 1 *> place *> ids 1 *> mode)
  | .RtBindBorrow => external (ids 1 *> place *> ids 1)
  | .CarryArith => external (ids 1 *> skip (tag 11) *> flag *> ids 3)
  | .BufPushWithinCap => external (ids 2 *> place *> ids 1)
  | .VolatileLoad | .VolatileStore => external (ids 2 *> skip (tag 4))
  | .Fork => external do
    match ← tag 5 with
    | 0 => ids 3; maybe -- Open
    | 1 => ids 4 -- Seal
    | 2 => ids 2 -- ReadToken
    | 3 => -- Publish
      ids 2
      if (← tag 2) = 0 then ids 1
      maybe
    | _ => ids 2 -- DropBox

-- Keep the source opcode and transfer until block decoding. Several
-- distinct operations can resolve to the same pure action.
def instruction (l : Layout) : Read (Instruction × Op × Option Ownership) := do
  let bytes ← get
  let first := l.stop - bytes.length
  let own ← opt (ownershipAt l.stop)
  let origin ← opt uint
  let some code := nth wireTable (← byte) | failure
  let decoded ← operands l own code
  let stop ← position l.stop
  skip u64
  skip u64
  let recognized := match code with
    | .Copy | .TakeSlot | .LoadPlace | .StorePlace | .DropSlot => decoded
    | _ => if own.isNone then decoded else none
  let (action,fields) := recognized.getD (.effect (bytes.take (stop-first)),[])
  let action := match action with
    | .direct d w id n _ => Action.direct d w id n (bytes.take (stop-first))
    | .variantRead d w id slot k field _ =>
      Action.variantRead d w id slot k field (bytes.take (stop-first))
    | other => other
  return (⟨action,origin,l.frame,first,stop,fields⟩,code,own)

def endBlock (l : Layout) (blocks : Nat) : Read Instruction := do
  let first ← position l.stop
  let targetId := idBelow blocks
  let (action,origin) ← (show Read (Action × Origin) from do
    match ← tag 6 with
    | 0 => return (.jump (← targetId),none)
    | 1 =>
      let a := Action.branch (← uint) (← targetId) (← targetId)
      skip (opt (ids 2))
      return (a,none)
    | 2 =>
      let x ← uint
      let .number t ← scalarKind | failure
      guard (l.reg x = some (.number t))
      let cases ← vector do return (← u64,← targetId)
      return (.switch x cases (← targetId),none)
    | 3 => return (.ret (← uint),← opt uint)
    | 4 => return (.trap (← tag 15),← opt uint)
    | _ => return (.interrupt,← opt uint))
  return ⟨action,origin,l.frame,first,← position l.stop,[]⟩

end Oath.BIR.Generic.V31
