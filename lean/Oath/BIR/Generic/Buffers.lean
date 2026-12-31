import Oath.BIR.Generic.Arrays

/- A buffer is owned by a frame location or reached through an exclusive
   ticket. Reads always use its live extent, including after a move, a
   wrapper-field replacement, or a release. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

def localBuffer (s : State) (m : Memory) (slot : Nat) (ty : BufferType) (n : Nat)
    (a : Nat → Datum) : BufferView :=
  ⟨n,a,fun i v => (s.write (.slot slot) (.buffer ty n (putWord a i v)),m)⟩

theorem bufNew_frame (p : Code) (mode : Mode) (s : State) (m : Memory) (d : Nat) (ty : BufferType) :
    let b := Datum.buffer ty 0 (fun _ => .other [])
    let t := s.write (.reg d) b
    execute p mode s m {action := .empty d ty} = .tick (.run t) m ∧
      t.frame.get (.reg d) = some b ∧ t.saved = s.saved ∧
      ∀ x, x ≠ .reg d → t.frame.get x = s.frame.get x := by
  intro b t
  exact ⟨rfl,by simp [t,Stack.write,Frame.write],rfl,fun x ne => (assign_frame s _ x b ne).1⟩

theorem buffer_live {s : State} (live : s.frame.get (.slot slot) = some (.buffer ty n a))
    (size : n < 2^64) (m : Memory) :
    bufferView s m slot ty false = some (localBuffer s m slot ty n a) := by
  simp [bufferView,live,guard,size,localBuffer]

theorem buffer_mismatch {s : State} (live : s.frame.get (.slot slot) = some (.buffer ty n a))
    (bad : wanted ≠ ty ∨ 2^64 ≤ n ∨ shared = true) (m : Memory) :
    bufferView s m slot wanted shared = none := by
  rcases bad with bad | bad | rfl
  · simp [bufferView,live,guard,bad]
  · simp [bufferView,live,guard,Nat.not_lt.mpr bad]
  · simp [bufferView,live,guard]

theorem bufFilled_step (count : operand s 64 r = some n) (value : operand s width src = some v)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    let b := Datum.buffer (.word width) n (fun _ => .word v)
    let t := s.write (.reg d) b
    execute p mode s m {action := .resize (.filled d r src width)} = .tick (.run t) m ∧
      t.frame.get (.reg d) = some b ∧ ∀ x, x ≠ .reg d → t.frame.get x = s.frame.get x := by
  intro b t
  exact ⟨by simp [execute,Resize.eval,count,value,t,b],by simp [t,Stack.write,Frame.write],
    fun x ne => (assign_frame s _ x b ne).1⟩

theorem bufPush_step (live : owner s slot width = some (n,a)) (value : operand s width src = some v)
    (size : n+1 < 2^64) (p : Code) (mode : Mode) (m : Memory) :
    let b := Datum.buffer (.word width) (n+1) (putWord a n v)
    let t := s.write (.slot slot) b
    execute p mode s m {action := .resize (.push slot src width)} = .tick (.run t) m ∧
      t.frame.get (.slot slot) = some b ∧ putWord a n v n = .word v ∧
      (∀ j, j < n → putWord a n v j = a j) ∧
      ∀ x, x ≠ .slot slot → t.frame.get x = s.frame.get x := by
  intro b t
  exact ⟨by simp [execute,Resize.eval,live,value,guard,size,t,b],by simp [t,Stack.write,Frame.write],
    ite_eq_left rfl,fun _ lt => ite_eq_right (Nat.ne_of_lt lt),fun x ne => (assign_frame s _ x b ne).1⟩

theorem bufTruncate_step (live : owner s slot width = some (n,a)) (len : operand s 64 r = some k)
    (p : Code) (mode : Mode) (m : Memory) :
    let b := Datum.buffer (.word width) (min n k) a
    let t := s.write (.slot slot) b
    execute p mode s m {action := .resize (.truncate slot r width)} = .tick (.run t) m ∧
      t.frame.get (.slot slot) = some b ∧ ∀ x, x ≠ .slot slot → t.frame.get x = s.frame.get x := by
  intro b t
  exact ⟨by simp [execute,Resize.eval,live,len,t,b],by simp [t,Stack.write,Frame.write],
    fun x ne => (assign_frame s _ x b ne).1⟩

theorem bufPop_frame (live : owner s slot width = some (n,a)) (nonempty : n ≠ 0)
    (last : a (n-1) = .word v) (small : v < 2^width) (d : Nat) (m : Memory) (o : Origin) :
    let t := popState s slot d width n a v
    let c := Check.bufPop d slot width
    checked s m o c .checked = .tick (.run t) m ∧ checked s m o c .proved = .tick (.run t) m ∧
      word t d = some v ∧ t.frame.get (.slot slot) = some (.buffer (.word width) (n-1) a) ∧
      t.saved = s.saved ∧ t.frame.pc = s.frame.pc+1 ∧
      ∀ x, x ≠ .reg d → x ≠ .slot slot → t.frame.get x = s.frame.get x := by
  intro t c
  have eval : c.eval s m = some (.ok (t,m)) := by
    simp [c,Check.eval,live,nonempty,last,guard,small,t]
  refine ⟨by simp [checked,checked.resolve,eval],by simp [checked,checked.resolve,eval],
    ?_,?_,rfl,rfl,?_⟩
  · simp [t,popState,word,write,Stack.write,Frame.write]
  · simp [t,popState,write,Stack.write,Frame.write]
  · intro x reg loc
    simp [t,popState,write,Stack.write,Frame.write,reg,loc]

theorem bufPop_empty (live : owner s slot width = some (0,a)) (d : Nat) (m : Memory) (o : Origin) :
    let c := Check.bufPop d slot width
    ¬Precondition c s m ∧ checked s m o c .checked = finish s m (.trap 3 o) ∧
      checked s m o c .proved = finish s m (.proofGap o) := by
  simp [Precondition,checked,checked.resolve,Check.eval,live]

theorem bufLen_step (live : bufferView s m slot ty shared = some a)
    (p : Code) (mode : Mode) (d : Nat) :
    execute p mode s m {action := .bufLen d slot ty shared} = .tick (.run (write s d a.size)) m ∧
      word (write s d a.size) d = some a.size ∧
      (write s d a.size).frame.get (.slot slot) = s.frame.get (.slot slot) :=
  ⟨by simp only [execute,live],(write_frame ..).1,(assign_frame s (.reg d) (.slot slot) _ (by nofun)).1⟩

theorem bufField_frame (live : bufferView s m slot ty shared = some a)
    (p : Code) (mode : Mode) (d : Nat) :
    let ref := Datum.bufferRef slot ty
    let t := s.write (.reg d) ref
    execute p mode s m {action := .bufField d slot ty shared} = .tick (.run t) m ∧
      t.frame.get (.reg d) = some ref ∧ t.saved = s.saved ∧
      (∀ x, x ≠ .reg d → t.frame.get x = s.frame.get x) ∧
      ∀ (u : State) q, u.frame.get (.slot q) = some ref → ∀ memory,
        (∀ kind loan, bufferView u memory q kind loan = none) ∧
        (∀ shape, view u memory q shape = none) := by
  intro ref t
  refine ⟨by simp only [execute,live]; rfl,by simp [t,Stack.write,Frame.write],rfl,
    fun x ne => (assign_frame s _ x _ ne).1,?_⟩
  intro u q stored memory
  simp [bufferView,view,stored,ref]
  rfl

theorem bufGet_iff (live : bufferView s m slot (.word w) shared = some a)
    (index : operand s 64 ix = some i) :
    Precondition (.bufGet d slot ix w shared) s m ↔
      i < a.size ∧ ∃ x, a.read i = .word x ∧ x < 2^w := by
  by_cases h : i < a.size
  · cases e : a.read i <;> simp [Precondition,Check.eval,live,index,h,e,guard,Option.bind_eq_some_iff]
  · simp [Precondition,Check.eval,live,index,h]

theorem bufSet_iff (live : bufferView s m slot (.word w) shared = some a)
    (index : operand s 64 ix = some i) (value : operand s w src = some v) :
    Precondition (.bufSet slot ix src w shared) s m ↔ i < a.size := by
  by_cases h : i < a.size <;> simp [Precondition,Check.eval,live,index,value,h]

theorem bufGet_step (live : bufferView s m slot (.word w) shared = some a)
    (index : operand s 64 ix = some i) (hit : i < a.size)
    (cell : a.read i = .word v) (fits : v < 2^w) (d : Nat) (o : Origin) :
    checked s m o (.bufGet d slot ix w shared) .checked = .tick (.run (write s d v)) m := by
  simp [checked,checked.resolve,Check.eval,live,index,hit,cell,guard,fits]

theorem bufSet_frame {s : State} (live : s.frame.get (.slot slot) = some (.buffer (.word w) n a))
    (size : n < 2^64) (index : operand s 64 ix = some i) (value : operand s w src = some v)
    (hit : i < n) (m : Memory) (o : Origin) :
    let next := putWord a i v
    let t := s.write (.slot slot) (.buffer (.word w) n next)
    checked s m o (.bufSet slot ix src w) .checked = .tick (.run t) m ∧
      bufferView t m slot (.word w) false = some (localBuffer t m slot (.word w) n next) ∧
      t.id = s.id ∧ t.saved = s.saved ∧ t.frame.pc = s.frame.pc+1 ∧
      (∀ x, x ≠ .slot slot → t.frame.get x = s.frame.get x) ∧
      (∀ other ty len b, other ≠ slot → s.frame.get (.slot other) = some (.buffer ty len b) →
        t.frame.get (.slot other) = some (.buffer ty len b)) := by
  intro next t
  have frame : ∀ x, x ≠ .slot slot → t.frame.get x = s.frame.get x :=
    fun x ne => (assign_frame s _ x _ ne).1
  refine ⟨?_,buffer_live (by simp [t,Stack.write,Frame.write]) size m,rfl,rfl,rfl,frame,?_⟩
  · simp [checked,checked.resolve,Check.eval,buffer_live live size m,localBuffer,index,value,hit,t,next]
  · intro other ty len b ne read
    exact (frame _ (fun h => ne (Loc.slot.inj h))).trans read

theorem bufRead_after_write {s : State}
    (live : s.frame.get (.slot slot) = some (.buffer (.word w) n a))
    (size : n < 2^64) (index : operand s 64 ix = some i) (value : operand s w src = some v)
    (hit : i < n) (read : operand s 64 r = some j) (inside : j < n)
    (m : Memory) (o : Origin) (d : Nat) :
    let t := s.write (.slot slot) (.buffer (.word w) n (putWord a i v))
    let get := checked t m o (.bufGet d slot r w) .checked
    checked s m o (.bufSet slot ix src w) .checked = .tick (.run t) m ∧
      (j = i → get = .tick (.run (write t d v)) m) ∧
      (j ≠ i → ∀ u, a j = .word u → u < 2^w → get = .tick (.run (write t d u)) m) := by
  intro t get
  obtain ⟨step,now,_,_,_,frame,_⟩ := bufSet_frame live size index value hit m o
  have idx : operand t 64 r = some j := by
    have same : t.frame.get (.reg r) = s.frame.get (.reg r) := frame _ (by nofun)
    simp only [operand,word,same] at read ⊢
    exact read
  refine ⟨step,fun same => bufGet_step now idx inside ?_ (operand_iff.mp value).2 d o,
    fun ne u old fits => bufGet_step now idx inside ?_ fits d o⟩
  · exact ite_eq_left same
  · exact (ite_eq_right ne).trans old

theorem buffer_bounds (live : bufferView s m slot (.word w) shared = some a)
    (index : operand s 64 ix = some i) (bad : a.size ≤ i) (value : operand s w src = some v)
    (d : Nat) (o : Origin) :
    let get := Check.bufGet d slot ix w shared
    let set := Check.bufSet slot ix src w shared
    checked s m o get .checked = finish s m (.trap 3 o) ∧
      checked s m o set .checked = finish s m (.trap 3 o) ∧
      checked s m o get .proved = finish s m (.proofGap o) ∧
      checked s m o set .proved = finish s m (.proofGap o) := by
  simp [checked,checked.resolve,Check.eval,live,index,value,Nat.not_lt.mpr bad]

theorem buffer_max (s : State) (m : Memory) (o : Origin) (n : Nat) (h : c.rejectsMax = true) :
    checked s m o c (.indexMax n) = finish s m .unsupported := by
  simp only [checked,h,ite_true]

theorem buffer_invalid (kind : c.rejectsMax = true) (bad : c.eval s m = none) :
    ¬Precondition c s m ∧ ∀ o b, checked s m o c b = finish s m .unsupported := by
  refine ⟨by simp [Precondition,bad],?_⟩
  intro o b
  cases b with
  | indexMax n => exact buffer_max s m o n kind
  | checked | proved => cases c <;> first | contradiction | simp only [checked,checked.resolve,bad]

theorem buffer_index_invalid (read : word s r = some i) (bad : 2^64 ≤ i) (m : Memory)
    (width slot d src : Nat) (shared : Bool) :
    (Check.bufGet d slot r width shared).eval s m = none ∧
    (Check.bufSet slot r src width shared).eval s m = none := by
  have ix : operand s 64 r = none := by simp [operand,read,guard]; exact bad
  simp [Check.eval,ix]

theorem buffer_value_invalid (live : bufferView s m slot (.word w) shared = some a)
    (index : operand s 64 ix = some i) (hit : i < a.size) (bad : 2^w ≤ v) (d src : Nat) :
    (a.read i = .word v → (Check.bufGet d slot ix w shared).eval s m = none) ∧
    (word s src = some v → (Check.bufSet slot ix src w shared).eval s m = none) := by
  constructor
  · intro cell
    simp [Check.eval,live,index,hit,cell,guard,Nat.not_lt.mpr bad]
  · intro source
    have invalid : operand s w src = none := by simp [operand,source,guard]; exact bad
    simp [Check.eval,live,index,invalid]

theorem take_frame (hit : fetch p (point s) = some i)
    (op : i.action = .copy (.reg d) (.slot slot) true)
    (live : s.frame.get (.slot slot) = some v) (w : World) :
    let t := s.write (.reg d) v (some (.slot slot))
    (∀ j, Step (dispatch p) (.run s,w) j ↔ j = (.run t,w)) ∧
      t.frame.get (.reg d) = some v ∧ t.frame.get (.slot slot) = none ∧
      t.saved = s.saved ∧ t.frame.pc = s.frame.pc+1 ∧
      ∀ x, x ≠ .reg d → x ≠ .slot slot → t.frame.get x = s.frame.get x := by
  intro t
  refine ⟨fun _ => tick_iff hit w ?_,?_,?_,rfl,rfl,?_⟩
  · simp only [execute,op,live]; rfl
  · simp [t,Stack.write,Frame.write]
  · simp [t,Stack.write,Frame.write]
  · intro x nd ns
    simp [t,Stack.write,Frame.write,nd,ns]

theorem vacant_slot {s : State} (gone : s.frame.get (.slot slot) = none)
    (p : Code) (mode : Mode) (m : Memory) (d : Nat) :
    (∀ shape, view s m slot shape = none) ∧
    (∀ ty shared, bufferView s m slot ty shared = none) ∧
    (∀ take, execute p mode s m {action := .copy (.reg d) (.slot slot) take} =
      finish s m .unsupported) := by
  simp [view,bufferView,execute,gone]

-- A field write is an assignment to exactly one wrapper. No reply can
-- change a sibling, and the reply may give this buffer any new extent.
theorem pureStore_frame (hit : fetch p (point s) = some i) (op : i.action = .pureStore slot)
    (w : World) (j : Config) :
    (Step (dispatch p) (.run s,w) j ↔ ∃ v, (.run (s.write (.slot slot) v),w) = j) ∧
      ∀ v, (s.write (.slot slot) v).saved = s.saved ∧
        ∀ x, x ≠ .slot slot → (s.write (.slot slot) v).frame.get x = s.frame.get x := by
  have h : dispatch p (.run s,w) = Packets.Op.assign (.slot slot) 0 := by
    simp only [dispatch,hit,execute,op]; rfl
  exact ⟨assign_iff h,fun v => ⟨rfl,fun x ne => (assign_frame s _ x v ne).1⟩⟩

theorem replace_length (hit : fetch p (point s) = some inst) (op : inst.action = .pureStore slot)
    (cached : word s len = some old) (index : operand s 64 r = some i)
    (before : i < old) (after : n ≤ i) (w : World) (width d : Nat) (a : Nat → Datum) :
    let t := s.write (.slot slot) (.buffer (.word width) n a)
    Step (dispatch p) (.run s,w) (.run t,w) ∧ word t len = some old ∧ n < old ∧
      execute p w.mode t w.memory {action := .bufLen d slot (.word width)} =
        .tick (.run (write t d n)) w.memory ∧
      ¬Precondition (.bufGet d slot r width) t w.memory := by
  intro t
  have size := Nat.lt_of_le_of_lt after (operand_iff.mp index).2
  have live : t.frame.get (.slot slot) = some (.buffer (.word width) n a) := by
    simp [t,Stack.write,Frame.write]
  have now := buffer_live live size w.memory
  have idx : operand t 64 r = some i := by
    simpa [t,operand,word,Stack.write,Frame.write] using index
  refine ⟨pure_slot hit op w _,?_,Nat.lt_of_le_of_lt after before,(bufLen_step now p w.mode d).1,?_⟩
  · simpa [t,word,Stack.write,Frame.write] using cached
  · intro ok
    exact Nat.not_lt_of_ge after ((bufGet_iff now idx).mp ok).1

namespace V31
variable {l : Layout} {p : Place}

-- A first field is a root buffer only for a declared, single-field
-- wrapper. In particular two sibling projections cannot share a root.
theorem Layout.bufferElem_exact (ok : l.bufferElem p = some elem) :
    (p.path = [] ∧ l.slot p.slot = some (.buffer elem)) ∨
      ∃ id ty, p.path = [.field 0 ty] ∧ l.slot p.slot = some (.record id) ∧
        l.records.lookup id = some [ty] ∧ nth l.types ty = some (.buffer elem) := by
  obtain ⟨slot,path⟩ := p
  delta bufferElem at ok
  obtain ⟨root,live,found⟩ := Option.bind_eq_some_iff.mp ok
  clear ok
  cases path with
  | nil =>
    cases root <;> cases found
    exact .inl ⟨rfl,live⟩
  | cons q rest =>
    cases q <;> try contradiction
    case field i ty =>
      cases i <;> try contradiction
      cases rest <;> try contradiction
      cases root <;> try contradiction
      case record id =>
        change (do
          guard (l.records.lookup id = some [ty])
          let some (.buffer e) := nth l.types ty | none
          pure e) = some elem at found
        obtain ⟨_,test,result⟩ := Option.bind_eq_some_iff.mp found
        have decl : l.records.lookup id = some [ty] := by
          unfold guard at test
          split at test <;> first | assumption | contradiction
        cases kind : nth l.types ty with
        | none => rw [kind] at result; contradiction
        | some k =>
          rw [kind] at result
          cases k <;> cases result
          exact .inr ⟨id,ty,rfl,live,decl,kind⟩

theorem bufNew_decode (dst : l.reg d = some (.buffer elem)) (ty : l.bufferType elem = some t) :
    project l none (.BufNew d elem) = plainOp (.empty d t) := by
  delta project
  simp [dst,ty,guard]

theorem bufFilled_decode (dst : l.reg d = some (.buffer elem))
    (count : l.reg n = some (.number ⟨64,false⟩)) (src : nth l.regs v = some elem)
    (width : l.elementWidth elem true = some w) :
    project l none (.BufFilled d n elem v) = plainOp (.resize (.filled d n v w)) := by
  delta project
  simp [guard,dst,count,src,width]

theorem resize_decode (role : nth l.slotKinds p.slot = some s)
    (owned : s = 0 ∨ s = 1 ∨ s = 3) (regular : l.compactStore p = false)
    (root : l.bufferElem p = some elem) (width : l.elementWidth elem true = some w)
    (reg : nth l.regs v = some elem) (size : l.reg n = some (.number ⟨64,false⟩))
    (mode : b = Bounds.checked ∨ b = .proved) (span : Wire.Span) :
    project l none (.BufPush p v) = plainOp (.resize (.push p.slot v w)) ∧
    project l none (.BufPop v p (b,span)) = some (.guard (.bufPop v p.slot w) b,[span]) ∧
    project l none (.BufTruncate p n) = plainOp (.resize (.truncate p.slot n w)) := by
  have access : l.resizeOwner p = some (elem,w) := by
    simp [Layout.resizeOwner,role,guard,owned,regular,root,width]
  delta project
  simp [access,reg,mode,guard,size,plainOp]

-- A pinned region may accept element stores. Its allocation and extent
-- remain fixed, so a resize through it cannot become a closed transfer.
theorem resize_refused (role : nth l.slotKinds p.slot = some 4 ∨ nth l.slotKinds p.slot = some 5)
    (v n : Nat) (b : Bounds × Wire.Span) (payload : List Nat) :
    rowAction l none (.BufPush p v) payload = plainOp (.effect payload) ∧
    rowAction l none (.BufPop v p b) payload = plainOp (.effect payload) ∧
    rowAction l none (.BufTruncate p n) payload = plainOp (.effect payload) := by
  have closed : l.resizeOwner p = none := by
    rcases role with h|h <;> simp [Layout.resizeOwner,h,guard]
  obtain ⟨mode,span⟩ := b
  have push : project l none (.BufPush p v) = none := by delta project; simp [closed]
  have pop : project l none (.BufPop v p (mode,span)) = none := by delta project; simp [closed]
  have truncate : project l none (.BufTruncate p n) = none := by delta project; simp [closed]
  delta rowAction
  rw [push,pop,truncate]
  exact ⟨rfl,rfl,rfl⟩

-- Get and set already require a word width. Field and length reads
-- resolve their buffer type with the same restriction on a loan.
theorem Layout.inout_word (ty : l.bufferType elem true = some t) :
    ∃ w, l.elementWidth elem true = some w ∧ t = .word w := by
  delta bufferType at ty
  cases h : l.elementWidth elem true with
  | none => rw [h] at ty; cases ty
  | some w => rw [h] at ty; cases ty; exact ⟨w,rfl,rfl⟩

theorem inout_buffer_word (kind : nth l.slotKinds p.slot = some 5) (root : l.bufferElem p = some elem)
    (ok : project l own (.LoadPlace d p) = some (a,fs) ∨
      project l own (.BufLen d (.place p)) = some (a,fs)) :
    ∃ w, l.elementWidth elem true = some w ∧ fs = [] ∧
      (a = .bufField d p.slot (.word w) true ∨ a = .bufLen d p.slot (.word w) true) := by
  have shared : l.inout p.slot = true := decide_eq_true kind
  rcases ok with load | len
  · rcases Layout.bufferElem_exact root with ⟨whole,_⟩ | ⟨id,ty,path,slot,decl,field⟩
    · rw [(inout_open kind whole own d []).2.2.1] at load; contradiction
    have wrapper : l.bufferRoot p.slot = true := by
      delta Layout.bufferRoot
      simp only [slot,decl,field]
    have fields : p.fields = true := by delta Place.fields; rw [path]; rfl
    change loadOp l own d p = _ at load
    delta loadOp at load
    rw [fields] at load
    split at load
    · cases load
    cases h : fieldSource d p own <;> rw [h] at load
    · cases load
    change fieldOp l p d true = _ at load
    delta fieldOp at load
    rw [path] at load
    simp only [List.getLast?_singleton,wrapper,root,shared,ite_true,Option.bind_eq_bind,
      Option.bind_some,Option.bind_eq_some_iff] at load
    obtain ⟨_,_,_,_,_,_,t,typed,eq⟩ := load
    obtain ⟨w,width,rfl⟩ := Layout.inout_word typed
    cases eq
    exact ⟨w,width,rfl,.inl rfl⟩
  · delta project at len
    simp only [root,shared,Option.bind_eq_bind,Option.bind_eq_some_iff] at len
    obtain ⟨_,_,t,typed,eq⟩ := len
    obtain ⟨w,width,rfl⟩ := Layout.inout_word typed
    cases eq
    exact ⟨w,width,rfl,.inr rfl⟩

theorem inout_object_open (kind : nth l.slotKinds p.slot = some 5) (root : l.bufferElem p = some elem)
    (obj : l.bufferType elem = some (.object t)) (own : Option Ownership) (r : Nat) (payload : List Nat) :
    project l own (.LoadPlace r p) = none ∧ project l own (.BufLen r (.place p)) = none ∧
    rowAction l own (.LoadPlace r p) payload = plainOp (.effect payload) ∧
    rowAction l own (.BufLen r (.place p)) payload = plainOp (.effect payload) := by
  have denied {a fs} (ok : project l own (.LoadPlace r p) = some (a,fs) ∨
      project l own (.BufLen r (.place p)) = some (a,fs)) : False := by
    obtain ⟨_,width,_⟩ := inout_buffer_word kind root ok
    delta Layout.bufferType at obj
    rw [width] at obj
    cases obj
  have load : project l own (.LoadPlace r p) = none := by
    cases h : project l own (.LoadPlace r p) with
    | none => rfl
    | some result => exact (denied (.inl h)).elim
  have len : project l own (.BufLen r (.place p)) = none := by
    cases h : project l own (.BufLen r (.place p)) with
    | none => rfl
    | some result => exact (denied (.inr h)).elim
  refine ⟨load,len,?_,?_⟩
  · delta rowAction; rw [load]; rfl
  · delta rowAction; rw [len]; cases own <;> rfl

theorem bufLen_decode (root : l.bufferElem p = some elem)
    (ty : l.bufferType elem (l.inout p.slot) = some t)
    (dst : l.reg d = some (.number ⟨64,false⟩)) :
    project l none (.BufLen d (.place p)) = plainOp (.bufLen d p.slot t (l.inout p.slot)) := by
  delta project
  simp [root,ty,dst,guard]

theorem buffer_decode (root : l.bufferElem p = some elem) (width : l.elementWidth elem true = some w)
    (reg : nth l.regs v = some elem) (idx : l.reg ix = some (.number ⟨64,false⟩))
    (mode : b = Bounds.checked ∨ b = .proved) (span : Wire.Span) :
    project l none (.BufGet v (.place p) ix (b,span) false) =
      some (.guard (.bufGet v p.slot ix w (l.inout p.slot)) b,[span]) ∧
    (nth l.slotKinds p.slot ≠ some 4 → project l none (.BufSet p ix v (b,span) false) =
      some (.guard (.bufSet p.slot ix v w (l.inout p.slot)) b,[span])) := by
  constructor
  · change bufferAccess l p ix v true false b span = _
    delta bufferAccess
    rcases mode with rfl | rfl <;> simp [root,width,reg,idx]
  · intro mutable
    change bufferAccess l p ix v false false b span = _
    delta bufferAccess
    rcases mode with rfl | rfl <;> simp [root,width,reg,idx,mutable]

theorem buffer_max_refused (l : Layout) (p : Place) (v ix n : Nat) (span : Wire.Span) (take : Bool) :
    project l none (.BufGet v (.place p) ix (.indexMax n,span) take) = none ∧
    project l none (.BufSet p ix v (.indexMax n,span) take) = none := by
  change bufferAccess l p ix v true take (.indexMax n) span = none ∧
    bufferAccess l p ix v false take (.indexMax n) span = none
  delta bufferAccess
  cases h : l.bufferElem p <;> simp

theorem wrapper_store {id : Nat} (root : l.slot slot = some (.record id)) (decl : l.records.lookup id = some [ty])
    (field : nth l.types ty = some (.buffer elem)) (reg : nth l.regs v = some ty)
    (regular : l.compactStore ⟨slot,[.field 0 ty]⟩ = false) (rw : nth l.slotKinds slot ≠ some 4)
    (owned : nth l.slotKinds slot ≠ some 5) :
    project l none (.StorePlace ⟨slot,[.field 0 ty]⟩ v) = plainOp (.pureStore slot) := by
  have permitted : l.immutableWrite ⟨slot,[.field 0 ty]⟩ = false := by
    delta Layout.immutableWrite
    dsimp only
    rw [ite_eq_right rw,root,show l.inout slot = false from decide_eq_false owned]; rfl
  have wrapper : l.bufferRoot slot = true := by
    delta Layout.bufferRoot
    simp only [root,decl,field]
  have valid : l.bufferElem ⟨slot,[.field 0 ty]⟩ = some elem := by
    delta Layout.bufferElem
    rw [show l.slot (Place.mk slot [.field 0 ty]).slot = some (.record id) from root]
    change (do
      guard (l.records.lookup id = some [ty])
      let some (.buffer e) := nth l.types ty | none
      pure e) = some elem
    rw [field,guard,ite_eq_left decl]
    rfl
  change storeOp l none ⟨slot,[.field 0 ty]⟩ v = _
  delta storeOp
  rw [permitted]
  dsimp only
  rw [show l.inout slot = false from decide_eq_false owned]
  change fieldOp l ⟨slot,[.field 0 ty]⟩ v false = _
  delta fieldOp
  simp [show Place.fields ⟨slot,[.field 0 ty]⟩ = true from rfl,root,wrapper,reg,valid,regular,
    rw,Layout.inout,owned,guard,plainOp]

end V31
end Oath.BIR.Generic
