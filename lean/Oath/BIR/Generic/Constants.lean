import Oath.BIR.Generic.Aggregates
import Oath.BIR.Generic.Arrays

/- A baked value is built only from earlier pool entries. Keep the
   specification relational: a child must exist, in position, with the
   value computed for that index. There is no fallback for missing data. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

namespace Initializer
abbrev Values := List (Nat × Datum)

inductive Children (prior : Values) : List Nat → List Datum → Prop where
  | nil : Children prior [] []
  | cons (hit : prior.lookup i = some v) (tail : Children prior ids vs) :
      Children prior (i::ids) (v::vs)

theorem children_iff {prior : Values} :
    ids.mapM (fun i => prior.lookup i) = some vs ↔ Children prior ids vs := by
  induction ids generalizing vs with
  | nil =>
    exact ⟨fun h => by cases h; exact .nil,fun h => by cases h; rfl⟩
  | cons i ids ih =>
    constructor
    · intro h
      rw [List.mapM_cons] at h
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨v,head,tail,rest,rfl⟩ := h
      exact .cons head (ih.mp rest)
    · intro h
      cases h with
      | cons head tail =>
        rw [List.mapM_cons,head,ih.mpr tail]
        rfl

theorem words_iff {xs : List Datum} :
    xs.mapM Datum.asWord = some raw ↔ xs = raw.map Datum.word := by
  induction xs generalizing raw with
  | nil => cases raw <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases x <;> cases raw <;> simp [Option.bind_eq_some_iff,ih]
    exact and_comm

inductive ValueOf (prior : Values) : InitNode → Datum → Prop where
  | word : ValueOf prior (.word n) (.word n)
  | text : ValueOf prior (.text xs) (.text xs)
  | make (fields : Children prior ids vs) : ValueOf prior (.make f ids) (f.pack vs)
  | fixed (items : Children prior ids vs) : ValueOf prior (.array none ids) (.fixed vs)
  | owned (items : Children prior ids (raw.map Datum.word)) (fits : raw.all (· < 2^w)) :
      ValueOf prior (.array (some w) ids) (.owned w raw.length (sliceWord raw))

theorem node_iff {node : InitNode} : node.eval prior = some v ↔ ValueOf prior node v := by
  constructor
  · intro h
    cases node with
    | word => cases h; exact .word
    | text => cases h; exact .text
    | make =>
      obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp h
      exact .make (children_iff.mp read)
    | array width ids =>
      obtain ⟨xs,read,made⟩ := Option.bind_eq_some_iff.mp h
      cases width with
      | none => cases made; exact .fixed (children_iff.mp read)
      | some w =>
        simp only [arrayData,Option.bind_eq_bind,Option.bind_eq_some_iff,words_iff] at made
        obtain ⟨raw,rfl,_,valid,eq⟩ := made
        unfold guard at valid
        split at valid
        · next small => cases eq; exact .owned (children_iff.mp read) small
        · cases valid
  · intro h
    cases h with
    | word | text => rfl
    | make fields | fixed fields => simp [InitNode.eval,children_iff.mpr fields,arrayData]
    | owned items fits =>
      rw [InitNode.eval,children_iff.mpr items,Option.bind_some]
      unfold arrayData
      simp only [Option.bind_eq_bind]
      rw [words_iff.mpr rfl,Option.bind_some]
      simp only [guard,ite_eq_left fits]
      rfl

inductive Builds : Values → List (Nat × InitNode) → Values → Prop where
  | nil : Builds prior [] prior
  | cons (head : ValueOf prior node v) (rest : Builds ((i,v)::prior) tail result) :
      Builds prior ((i,node)::tail) result

theorem builds_iff {prior : Values} {rows : List (Nat × InitNode)} :
    (rows.foldlM (fun acc (i,row) => do return (i,← row.eval acc) :: acc) prior : Option Values) =
      some result ↔ Builds prior rows result := by
  induction rows generalizing prior with
  | nil => exact ⟨fun h => by cases h; exact .nil,fun h => by cases h; rfl⟩
  | cons entry rows ih =>
    obtain ⟨i,node⟩ := entry
    rw [List.foldlM_cons]
    constructor
    · intro h
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,⟨v,head,rfl⟩,rest⟩ := h
      exact .cons (node_iff.mp head) (ih.mp rest)
    · intro h
      cases h with
      | cons head rest =>
        simp only [node_iff.mpr head,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        exact ih.mpr rest

theorem eval_iff {c : Initializer} :
    c.eval = some v ↔ ∃ values, Builds [] c.rows values ∧ values.lookup c.root = some v := by
  rw [eval,Option.bind_eq_bind,Option.bind_eq_some_iff]
  exact exists_congr fun _ => and_congr_left' builds_iff

end Initializer

theorem array_words (ready : gather s args = some (raw.map Datum.word))
    (small : raw.all (· < 2^w)) (d : Nat) (p : Code) (mode : Mode) (m : Memory) :
    execute p mode s m {action := .array d (some w) args} =
      .tick (.run (s.write (.reg d) (.owned w raw.length (sliceWord raw)))) m ∧
      ∀ i r, Wire.itemAt args i = some r →
        (Wire.itemAt raw i).map Datum.word = s.frame.get (.reg r) := by
  constructor
  · have ok : arrayArgs s (some w) args = some (.owned w raw.length (sliceWord raw)) := by
      rw [arrayArgs,ready,Option.bind_some]
      unfold arrayData
      simp only [Option.bind_eq_bind]
      rw [Initializer.words_iff.mpr rfl,Option.bind_some]
      simp only [guard,ite_eq_left small]
      rfl
    simp only [execute,ok]
  · intro i r atIndex
    rw [← gather_field ready atIndex]
    clear ready small atIndex
    induction raw generalizing i with
    | nil => cases i <;> rfl
    | cons _ _ ih => cases i <;> first | rfl | exact ih _

theorem baked_frame (built : Initializer.Builds [] c.rows values)
    (root : values.lookup c.root = some v) (s : State) (d : Nat)
    (p : Code) (mode : Mode) (m : Memory) :
    let t := s.write (.reg d) v
    execute p mode s m {action := .baked d c} = .tick (.run t) m ∧
      t.frame.get (.reg d) = some v ∧ t.saved = s.saved ∧
      ∀ loc, loc ≠ .reg d → t.frame.get loc = s.frame.get loc := by
  have ok : c.eval = some v := Initializer.eval_iff.mpr ⟨_,built,root⟩
  exact ⟨by simp only [execute,ok],by simp [Stack.write,Frame.write],rfl,
    fun loc ne => (assign_frame s _ loc _ ne).1⟩

namespace V31

theorem Pool.unplain {p : Pool} (bad : (nth p.plain ty).getD false = false) (root : Nat) :
    p.compile root ty = none := by
  delta compile
  rw [bad,guard,ite_eq_right Bool.false_ne_true]
  rfl

theorem Pool.leaves (p : Pool) (b : Bool) (xs : List Nat) (ok : validText xs)
    (t : Integer) (small : n < 2^t.bits) :
    p.node .unit .unit = some (.word 0,[]) ∧
      p.node .boolean (.boolean b) = some (.word b.toNat,[]) ∧
      p.node .text (.text xs) = some (.text xs,[]) ∧
      p.node (.number t) (.scalar (.number t) n) = some (.word n,[]) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · delta node
    simp [guard,ok]
  · delta node
    simp [guard,show (Kind.number t).wordWidth = some t.bits from rfl,small]

theorem Pool.products (p : Pool) (size : ids.length = ts.length)
    (elem : nth p.types t = some k) (plain : (nth p.plain t).getD false) :
    p.node (.tuple ts) (.tuple ids) = some (.make .tuple ids,ids.zip ts) ∧
      p.node (.array t ids.length) (.array ids) = some (.array k.wordWidth ids,ids.map (·,t)) := by
  constructor
  · delta node
    simp [guard,size]
  · delta node
    simp only [elem,plain,guard,ite_true]
    rfl

theorem Pool.record_fields {p : Pool} {decl : StructDef} {id : Nat} {fields : ConstFields}
    (unique : p.structs.filter (·.id == id) = [decl])
    (layout : decl.layout p.types = some (id,ts))
    (count : fields.length = decl.fields.items.length)
    (distinct : (decl.fields.items.map Field.name).Pairwise (· ≠ ·))
    (children : (decl.fields.items.map Field.name).mapM (fun name => fields.lookup name) = some ids) :
    p.node (.record id) (.record id fields) = some (.make (.record id) ids,ids.zip ts) := by
  delta node
  simp only [guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some,unique,layout]
  rw [ite_eq_left (And.intro (by rw [List.length_map,count]) distinct),children]
  rfl

theorem constant_refused {l : Layout} {c : Constant} {id : Nat}
    (unique : l.consts.filter (fun row => row.id == id) = [c])
    (bad : c.value = none ∨ nth l.regs d ≠ some c.ty ∨
      ∃ plan, c.value = some plan ∧ plan.eval = none) :
    loadConstant l d id = none := by
  delta loadConstant
  simp only [unique]
  rcases bad with missing | bad | ⟨plan,found,failed⟩
  · rw [missing]; rfl
  · cases c.value <;> simp [guard,bad]
  · rw [found]
    simp [guard,failed]

theorem baked_decode {l : Layout} {c : Constant} {plan : Initializer} {id : Nat}
    (unique : l.consts.filter (fun row => row.id == id) = [c])
    (value : c.value = some plan) (dest : nth l.regs d = some c.ty)
    (typed : l.reg d = some k) (result : plan.eval = some v) :
    project l none (.LoadConstDef d id) = plainOp (.baked d plan) ∧
      ∃ values, Initializer.Builds [] plan.rows values ∧ values.lookup plan.root = some v := by
  refine ⟨?_,Initializer.eval_iff.mp result⟩
  change loadConstant l d id = _
  simp [loadConstant,unique,value,dest,typed,result,guard,plainOp]

theorem baked_open {id : Nat} (missing : loadConstant l d id = none) (own : Option Ownership) (bytes : List Nat) :
    rowAction l own (.LoadConstDef d id) bytes = plainOp (.effect bytes) := by
  have denied : project l own (.LoadConstDef d id) = none := missing
  delta rowAction
  rw [denied]
  cases own <;> rfl

theorem baked_unsupported (pool : Pool) (t : Kind) (id len : Nat) (name : List Nat)
    (fields : ConstFields) :
    pool.node t (.enumeration id name fields) = none ∧
      pool.node t (.sliceSummary len) = none ∧ pool.node t (.bufSummary len) = none ∧
      pool.node t .fnSummary = none ∧ pool.node t (.variantSummary name) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end V31
end Oath.BIR.Generic
