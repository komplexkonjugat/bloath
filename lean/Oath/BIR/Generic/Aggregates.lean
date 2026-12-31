import Oath.BIR.Generic.Enum
import Oath.BIR.Generic.Scalar

/- A field path records each enclosing product or active variant. The
   update laws quantify over the contents, including other aggregates
   and buffers, without requiring equality tests on their read functions. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Form.unpack_pack (f : Form) (xs : List Datum) : f.unpack (f.pack xs) = some xs := by
  cases f <;> simp [Form.unpack,Form.pack]

theorem item_set {α : Type} {xs : List α} {x : α} (atIndex : Wire.itemAt xs i = some x) (v : α) :
    Wire.itemAt (xs.set i v) i = some v := by
  induction xs generalizing i with
  | nil => cases i <;> contradiction
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih atIndex

theorem item_other {α : Type} (xs : List α) (v : α) (ne : j ≠ i) :
    Wire.itemAt (xs.set i v) j = Wire.itemAt xs j := by
  induction xs generalizing i j with
  | nil => cases i <;> cases j <;> rfl
  | cons x xs ih =>
    cases i <;> cases j <;> first | contradiction | rfl | exact ih (Nat.succ_ne_succ_iff.mp ne)

theorem gather_field (ready : gather s args = some fields) (arg : Wire.itemAt args i = some r) :
    Wire.itemAt fields i = s.frame.get (.reg r) := by
  unfold gather at ready
  induction args generalizing fields i with
  | nil => cases i <;> contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ready
    obtain ⟨v,read,vs,rest,eq⟩ := (show ∃ v, s.frame.get (.reg x) = some v ∧
      ∃ vs, gather s xs = some vs ∧ v :: vs = fields from by
        simpa [gather,Option.bind_eq_some_iff] using ready)
    subst fields
    cases i with
    | zero => cases arg; exact read.symm
    | succ j => exact ih rest (i := j) arg

theorem read_after_make (ready : gather s args = some fields) (f : Form) (d : Nat)
    (p : Code) (mode : Mode) (m : Memory) :
    let t := s.write (.reg d) (f.pack fields)
    execute p mode s m {action := .make d f args} = .tick (.run t) m ∧
      t.frame.get (.reg d) = some (f.pack fields) ∧
      (∀ i r, Wire.itemAt args i = some r →
        projectField t (.reg d) [(f,i)] = s.frame.get (.reg r)) ∧
      ∀ loc, loc ≠ .reg d → t.frame.get loc = s.frame.get loc := by
  intro t
  have hit : t.frame.get (.reg d) = some (f.pack fields) := by simp [t,Stack.write,Frame.write]
  refine ⟨by simp only [execute,ready]; rfl,hit,?_,fun loc ne => (assign_frame s _ loc _ ne).1⟩
  intro i r arg
  rw [← gather_field ready arg]
  simp [projectField,hit,Datum.readPath,Form.unpack_pack]

theorem extract_step (live : projectField s src path = some v) (d : Nat)
    (p : Code) (mode : Mode) (m : Memory) :
    let t := s.write (.reg d) v
    execute p mode s m {action := .extract d src path} = .tick (.run t) m ∧
      t.frame.get (.reg d) = some v ∧ t.saved = s.saved ∧
      ∀ loc, loc ≠ .reg d → t.frame.get loc = s.frame.get loc := by
  exact ⟨by simp only [execute,live],by simp [Stack.write,Frame.write],rfl,
    fun loc ne => (assign_frame s _ loc _ ne).1⟩

theorem Datum.read_after_write {old : Datum} (ok : old.writePath value path = some new) :
    new.readPath path = some value := by
  induction path generalizing old new with
  | nil => cases ok; rfl
  | cons edge path ih =>
    obtain ⟨f,i⟩ := edge
    simp [writePath,Option.bind_eq_some_iff] at ok
    obtain ⟨xs,_,child,atIndex,v,wrote,rfl⟩ := ok
    simp [readPath,Form.unpack_pack,item_set atIndex,ih wrote]

-- Paths can diverge under any number of common enclosing fields.
inductive Apart : FieldPath → FieldPath → Prop where
  | sibling (ne : j ≠ i) : Apart ((f,i)::xs) ((f,j)::ys)
  | inside (rest : Apart xs ys) : Apart ((f,i)::xs) ((f,i)::ys)

theorem Datum.sibling {old : Datum} {other : FieldPath} (ok : old.writePath value path = some new)
    (different : Apart path other) : new.readPath other = old.readPath other := by
  induction different generalizing old new with
  | sibling ne =>
    simp [writePath,Option.bind_eq_some_iff] at ok
    obtain ⟨xs,root,child,_,v,_,rfl⟩ := ok
    simp [readPath,Form.unpack_pack,root,item_other _ _ ne]
  | inside _ ih =>
    simp [writePath,Option.bind_eq_some_iff] at ok
    obtain ⟨xs,root,child,atIndex,v,wrote,rfl⟩ := ok
    simp [readPath,Form.unpack_pack,root,item_set atIndex,atIndex,ih wrote]

theorem update_frame {s : State} (current : s.frame.get (.slot slot) = some old)
    (source : s.frame.get (.reg src) = some v) (ok : old.writePath v path = some new)
    (take : Bool) (p : Code) (mode : Mode) (m : Memory) :
    let t := s.write (.slot slot) new (if take then some (.reg src) else none)
    execute p mode s m {action := .update slot src path take} = .tick (.run t) m ∧
      projectField t (.slot slot) path = some v ∧
      (∀ other, Apart path other → projectField t (.slot slot) other = projectField s (.slot slot) other) ∧
      (∀ j, j ≠ slot → t.frame.get (.slot j) = s.frame.get (.slot j)) ∧
      (∀ r, t.frame.get (.reg r) = if take ∧ r = src then none else s.frame.get (.reg r)) ∧
      t.saved = s.saved ∧ t.frame.pc = s.frame.pc+1 := by
  intro t
  have present : t.frame.get (.slot slot) = some new := by simp [t,Stack.write,Frame.write]
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp [execute,updateField,current,source,ok,t]
  · simp [projectField,present,Datum.read_after_write ok]
  · intro other apart
    simp [projectField,present,current,Datum.sibling ok apart]
  · intro j ne
    cases take <;> simp [t,Stack.write,Frame.write,ne]
  · intro r
    cases take <;> simp [t,Stack.write,Frame.write]

theorem sibling_buffer {s : State} (current : s.frame.get (.slot slot) = some old)
    (source : s.frame.get (.reg src) = some v) (ok : old.writePath v path = some new)
    (inside : Apart path sibling)
    (live : projectField s (.slot slot) sibling = some (.buffer ty n a))
    (take : Bool) (p : Code) (mode : Mode) (m : Memory) :
    let t := s.write (.slot slot) new (if take then some (.reg src) else none)
    execute p mode s m {action := .update slot src path take} = .tick (.run t) m ∧
      projectField t (.slot slot) sibling = some (.buffer ty n a) ∧
      ∀ j kind len b, j ≠ slot → s.frame.get (.slot j) = some (.buffer kind len b) →
        t.frame.get (.slot j) = some (.buffer kind len b) := by
  obtain ⟨step,_,same,frame,_⟩ := update_frame current source ok take p mode m
  exact ⟨step,(same _ inside).trans live,fun j _ _ _ ne h => (frame j ne).trans h⟩

theorem missing_field (absent : projectField s src path = none) (d : Nat)
    (p : Code) (mode : Mode) (m : Memory) :
    execute p mode s m {action := .extract d src path} = finish s m .unsupported := by
  simp only [execute,absent]

theorem enum_recovery (ready : gather s args = some fields) (fits : k < 2^width)
    (decl d dst : Nat) (p : Code) (mode : Mode) (m : Memory) :
    let t := s.write (.reg d) (.variant decl k fields)
    execute p mode s m {action := .make d (.variant decl k) args} = .tick (.run t) m ∧
      execute p mode t m {action := .enumTag dst width decl d} = .tick (.run (write t dst k)) m ∧
      ∀ i r v payload, Wire.itemAt args i = some r → s.frame.get (.reg r) = some v →
        execute p mode t m {action := .variantRead dst decl (.reg d) k i payload} =
          .tick (.run (t.write (.reg dst) v)) m := by
  intro t
  obtain ⟨step,_,recover,_⟩ := read_after_make ready (.variant decl k) d p mode m
  refine ⟨step,?_,?_⟩
  · simp [t,execute,readTag,Stack.write,Frame.write,guard,fits]
  · intro i r v payload arg read
    have hit : projectField t (.reg d) [(.variant decl k,i)] = some v :=
      (recover i r arg).trans read
    simp only [execute,hit]

theorem active_payload {s : State} {id : Nat} (live : s.frame.get src = some (.variant id tag xs))
    (field : Wire.itemAt xs i = some v) (d : Nat) (payload : List Nat)
    (p : Code) (mode : Mode) (m : Memory) :
    execute p mode s m {action := .variantRead d id src tag i payload} =
      .tick (.run (s.write (.reg d) v)) m := by
  simp [execute,projectField,live,Datum.readPath,Form.unpack,field]

theorem payload_refused {s : State} {id : Nat} (live : s.frame.get src = some (.variant id tag xs))
    (bad : decl ≠ id ∨ k ≠ tag ∨ xs.length ≤ i) (d : Nat) (payload : List Nat)
    (p : Code) (mode : Mode) (m : Memory) :
    execute p mode s m {action := .variantRead d decl src k i payload} = .request payload := by
  have absent (lt : xs.length ≤ i) : Wire.itemAt xs i = none := by
    clear live bad
    induction xs generalizing i with
    | nil => cases i <;> rfl
    | cons x xs ih =>
      cases i with
      | zero => contradiction
      | succ i => exact ih (Nat.le_of_succ_le_succ lt)
  by_cases same : decl = id ∧ k = tag
  · have out := (bad.resolve_left (fun h => h same.1)).resolve_left (fun h => h same.2)
    simp [execute,projectField,live,Datum.readPath,Form.unpack,same.1,same.2,absent out]
  · simp [execute,projectField,live,Datum.readPath,Form.unpack,same]

theorem tag_refused {s : State} {id : Nat} (live : s.frame.get (.reg r) = some (.variant id k xs))
    (bad : id ≠ decl ∨ 2^width ≤ k) (d : Nat) (p : Code) (mode : Mode) (m : Memory) :
    execute p mode s m {action := .enumTag d width decl r} = finish s m .unsupported := by
  rcases bad with bad | bad
  · simp [execute,readTag,live,guard,bad]; rfl
  · simp [execute,readTag,live,guard,Nat.not_lt.mpr bad]; rfl

namespace V31

-- Each edge must agree with the declaration of its parent, including
-- edges before the one that determines the destination register type.
inductive TypedPath (l : Layout) : Kind → List Projection → FieldPath → Prop where
  | nil : TypedPath l k [] []
  | field (parent : l.parts k = some (f,items)) (index : nth items i = some ty)
      (child : nth l.types ty = some next) (tail : TypedPath l next rest path) :
      TypedPath l k (.field i ty :: rest) ((f,i)::path)

theorem Layout.path_iff {l : Layout} {path : FieldPath} :
    l.path k projections = some path ↔ TypedPath l k projections path := by
  constructor
  · intro valid
    induction projections generalizing k path with
    | nil => cases valid; exact .nil
    | cons edge rest ih =>
      cases edge <;> try contradiction
      simp [Layout.path,Option.bind_eq_some_iff,guard] at valid
      obtain ⟨f,items,parts,index,next,child,tail,ok,rfl⟩ := valid
      exact .field parts index child (ih ok)
  · intro typed
    induction typed with
    | nil => rfl
    | field parts index child _ ih => simp [Layout.path,parts,index,guard,child,ih]

theorem field_decode (root : l.slot q.slot = some k) (edges : q.fields)
    (last : q.path.getLast? = some (.field i ty)) (reg : nth l.regs r = some ty)
    (regular : l.compactStore q = false) (owned : l.inout q.slot = false)
    (product : l.bufferRoot q.slot = false) (typed : TypedPath l k q.path path)
    (take : Bool) :
    fieldOp l q r true = plainOp (.extract r (.slot q.slot) path) ∧
      (nth l.slotKinds q.slot ≠ some 4 →
        fieldOp l q r false take = plainOp (.update q.slot r path take)) := by
  have hit := Layout.path_iff.mpr typed
  constructor
  · delta fieldOp
    simp [root,edges,last,reg,regular,owned,product,hit,guard,plainOp]
  · intro mutable
    delta fieldOp
    simp [root,edges,last,reg,regular,owned,product,hit,mutable,guard,plainOp]

theorem field_load (edges : q.fields) (owned : l.inout q.slot = false)
    (source : fieldSource d q own) :
    project l own (.LoadPlace d q) = fieldOp l q d true := by
  change loadOp l own d q = _
  delta loadOp
  rw [owned,edges,source]
  rfl

theorem field_store (writable : l.immutableWrite q = false) (direct : q.derefs = false)
    (localSlot : l.inout q.slot = false) (path : q.path = .field i ty :: rest) (r : Nat) :
    project l none (.StorePlace q r) = fieldOp l q r false ∧
      project l (some (.replace (.root q) ⟨1,r⟩)) (.StorePlace q r) = fieldOp l q r false true := by
  change storeOp l none q r = _ ∧ storeOp l (some (.replace (.root q) ⟨1,r⟩)) q r = _
  delta storeOp
  rw [writable,direct,localSlot,path]
  constructor
  · rfl
  · simp [path]

theorem makeFields_decode (regs : args.mapM (nth l.regs) = some ts)
    (known : ts.all fun t => (nth l.types t).isSome) (d : Nat) (f : Form) :
    makeFields l d f ts args = plainOp (.make d f args) := by
  rw [makeFields,guard,ite_eq_left (And.intro regs known)]
  rfl

theorem tuple_decode (dst : nth l.regs d = some ty) (kind : nth l.types ty = some (.tuple ts))
    (regs : args.mapM (nth l.regs) = some ts) (known : ts.all fun t => (nth l.types t).isSome) :
    project l none (.MakeTuple d ty args) = plainOp (.make d .tuple args) := by
  change makeTuple l d ty args = _
  delta makeTuple
  rw [guard,ite_eq_left dst,kind]
  exact makeFields_decode regs known d .tuple

theorem record_decode (dst : l.reg d = some (.record decl)) (regular : l.compact.contains decl = false)
    (layout : l.records.lookup decl = some ts) (product : l.wrapper ts = false)
    (regs : args.mapM (nth l.regs) = some ts) (known : ts.all fun t => (nth l.types t).isSome) :
    project l none (.MakeStruct d decl args) = plainOp (.make d (.record decl) args) := by
  change makeRecord l d decl args = _
  have ok : (!l.compact.contains decl) = true ∧ l.reg d = some (.record decl) :=
    ⟨by rw [regular]; rfl,dst⟩
  delta makeRecord
  rw [guard,ite_eq_left ok,layout]
  rw [Option.bind_eq_bind,Option.pure_def,Option.bind_some,Option.bind_eq_bind,Option.bind_some,
    product,ite_eq_right Bool.false_ne_true]
  exact makeFields_decode regs known d (.record decl)

theorem extract_decode (reg : nth l.regs src = some ty) (base : nth l.types ty = some k)
    (layout : l.parts k = some (f,ts)) (index : nth ts i = some t)
    (result : nth l.regs d = some t) (known : nth l.types t = some kind) :
    project l none (.ExtractField d ty src i) = plainOp (.extract d (.reg src) [(f,i)]) := by
  delta project
  simp [reg,base,layout,index,result,known,guard,plainOp]

theorem enum_decode (dst : l.reg d = some (.enumeration decl)) (arm : l.arm decl k = some ts)
    (regs : args.mapM (nth l.regs) = some ts) (known : ts.all fun t => (nth l.types t).isSome) :
    project l none (.MakeEnum d decl k args) = plainOp (.make d (.variant decl k) args) := by
  delta project
  simp [dst,arm,makeFields_decode regs known,guard,plainOp]

theorem tag_decode (reg : l.reg src = some (.enumeration decl))
    (dst : l.reg d = some (.number ⟨width,false⟩)) (regular : l.compact.contains decl = false)
    (layout : l.enums.lookup decl = some e) (fits : e.variants.length ≤ 2^width) :
    project l none (.ExtractEnumTag d decl src) = plainOp (.enumTag d width decl src) := by
  change enumTagOp l d decl src = _
  delta enumTagOp
  rw [dst,Option.bind_eq_bind,Option.bind_some]
  change (do
    let data ← l.enums.lookup decl
    guard (!l.compact.contains decl ∧ !false ∧ l.reg src = some (Kind.enumeration decl) ∧
      data.variants.length ≤ 2^width)
    plainOp (.enumTag d width decl src) : Decoded) = _
  rw [layout,Option.bind_eq_bind,Option.bind_some,guard,
    ite_eq_left (And.intro (by rw [regular]; rfl) ⟨rfl,reg,fits⟩)]
  rfl

theorem payload_decode (reg : l.reg src = some (.enumeration decl))
    (arm : l.arm decl tag = some ts) (index : nth ts i = some ty)
    (dst : nth l.regs d = some ty) (known : nth l.types ty = some kind) (bytes : List Nat) :
    rowAction l none (.ExtractEnumField d decl tag i src) bytes =
      plainOp (.variantRead d decl (.reg src) tag i bytes) := by
  have h : project l none (.ExtractEnumField d decl tag i src) =
      plainOp (.variantRead d decl (.reg src) tag i []) := by
    delta project
    simp [reg,arm,index,dst,known,guard,plainOp,variantOp]
  delta rowAction
  rw [h]; rfl

theorem variant_load (slot : l.slot j = some (.enumeration decl)) (owned : l.inout j = false)
    (arm : l.arm decl tag = some ts) (index : nth ts i = some ty)
    (dst : nth l.regs d = some ty) (known : nth l.types ty = some kind) (loan : Nat) (bytes : List Nat) :
    let q := Place.mk j [.variant tag i ty]
    rowAction l (some (.read d (.root q) loan)) (.LoadPlace d q) bytes =
      plainOp (.variantRead d decl (.slot j) tag i bytes) := by
  intro q
  have hit : project l (some (.read d (.root q) loan)) (.LoadPlace d q) =
      plainOp (.variantRead d decl (.slot j) tag i []) := by
    change loadOp l _ d q = _
    have same : fieldSource d q (some (.read d (.root q) loan)) = true :=
      decide_eq_true ⟨rfl,rfl,rfl⟩
    delta loadOp
    rw [same,show l.inout q.slot = false from owned,show q.fields = false from rfl,
        show q.path = [.variant tag i ty] from rfl,show l.slot q.slot = _ from slot,dst]
    have sameType : (some ty != some ty) = false := by
      change (!(Nat.beq ty ty)) = false
      rw [Nat.beq_refl]; rfl
    simp only [sameType]
    change variantOp l d decl tag i (.slot j) = _
    simp [variantOp,arm,index,dst,known,guard,plainOp]
  delta rowAction
  rw [hit]; rfl

theorem variant_copy (slot : l.slot j = some (.enumeration decl)) (temp : nth l.slotKinds j = some 1)
    (width : l.elementWidth ty true = some w) (arm : l.arm decl tag = some ts)
    (index : nth ts i = some ty) (dst : nth l.regs d = some ty)
    (known : nth l.types ty = some kind) (bytes : List Nat) :
    let q := Place.mk j [.variant tag i ty]
    rowAction l (some (.copy d (.root q))) (.LoadPlace d q) bytes =
      plainOp (.variantRead d decl (.slot j) tag i bytes) := by
  intro q
  have hit : project l (some (.copy d (.root q))) (.LoadPlace d q) =
      plainOp (.variantRead d decl (.slot j) tag i []) := by
    change loadOp l _ d q = _
    have same : fieldSource d q (some (.copy d (.root q))) = true := decide_eq_true ⟨rfl,rfl,rfl⟩
    have owned : l.inout j = false := by simp [Layout.inout,temp]
    delta loadOp
    rw [same,show l.inout q.slot = false from owned,show q.fields = false from rfl,
        show q.path = [.variant tag i ty] from rfl,show l.slot q.slot = _ from slot,dst,
        show nth l.slotKinds q.slot = _ from temp]
    have sameType : (some ty != some ty) = false := by
      change (!(Nat.beq ty ty)) = false
      rw [Nat.beq_refl]; rfl
    simp only [sameType,width,Option.isNone_some,not_true_eq_false,ne_eq,or_self,
      Bool.false_eq_true,ite_false,ite_true,Bool.not_true,Bool.or_self]
    change variantOp l d decl tag i (.slot j) = _
    simp [variantOp,arm,index,dst,known,guard,plainOp]
  delta rowAction
  rw [hit]; rfl

end V31
end Oath.BIR.Generic
