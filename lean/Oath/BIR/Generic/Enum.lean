import Oath.BIR.Generic.Batch

/- The enum rule is local to a typed entry. The case table, the saved
   scrutinee and the payload read must all refer to the same switch.
   The machine retains the default trap and opens an interaction for an
   inactive field. No instruction or control-flow edge is rewritten. -/
namespace Oath.BIR.Generic.V31
set_option backward.match.sparseCases false

structure EnumSwitch where
  id : Nat
  decl : Nat
  param : Nat
  temp : Nat
  load : Nat
  reload : Nat
  discr : Nat
  width : Nat
  arities : List Nat
  cases : List (Nat × Nat)
  fallback : Nat

namespace EnumSwitch

-- Lean's default Nat instances go through the linear order and choice.
-- List lookup only needs the two elementary laws of natural equality.
local instance : ReflBEq Nat where
  rfl := Nat.beq_refl _
local instance : LawfulBEq Nat where
  eq_of_beq := Nat.eq_of_beq_eq_true

def covers (fallback : Nat) : Nat → List Nat → List (Nat × Nat) → Bool
  | _,[],[] => true
  | n,_::ns,(k,b)::cs =>
    k == n && b != 0 && b != fallback && covers fallback (n+1) ns cs
  | _,_,_ => false

theorem covered {fallback start : Nat} (ok : covers fallback start ns cs = true) (typed : nth ns k = some len) :
    k < ns.length ∧ ∃ b, cs.lookup (start+k) = some b ∧ b ≠ 0 ∧ b ≠ fallback := by
  induction ns generalizing start cs k with
  | nil => cases k <;> contradiction
  | cons n ns ih =>
    cases cs with
    | nil => contradiction
    | cons row cs =>
      obtain ⟨j,b⟩ := row
      simp only [covers,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
      obtain ⟨⟨⟨rfl,nz⟩,ne⟩,rest⟩ := ok
      cases k with
      | zero => exact ⟨Nat.zero_lt_succ _,b,List.lookup_cons_self,nz,ne⟩
      | succ k =>
        obtain ⟨lt,t,hit,other⟩ := ih rest (k := k) typed
        have diff : j+k.succ ≠ j := Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k))
        refine ⟨Nat.succ_lt_succ lt,t,?_,other⟩
        rw [List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
        rw [Nat.succ_add] at hit
        exact hit

abbrev At (p : Code) (site : Site) (a : Action) :=
  (fetch p site).map Instruction.action = some a

theorem member [BEq α] [LawfulBEq α] {xs : List (α × β)} (h : xs.lookup k = some b) :
    (k,b) ∈ xs := by
  obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right l (.head _)

-- Check the other predecessors, including jumps from ignored arms.
-- The only permitted variant read names the first pc of its own arm.
def allowed (d : EnumSwitch) (b pc : Nat) : Action → Bool
  | .variantRead _ decl (.slot slot) k field _ =>
    decide (pc = 0 ∧ decl = d.decl ∧ slot = d.temp ∧ d.cases.lookup k = some b) &&
      (nth d.arities k).any (fun n => decide (field < n))
  | .jump t => decide (t ≠ 0 ∧ t ≠ d.fallback) && d.cases.all (fun c => c.2 != t)
  | .ret .. | .literal .. | .baked .. | .copy .. | .fp .. | .simd .. | .drop .. | .cast .. | .binary .. | .complement .. | .negWrap ..
  | .empty .. | .fill .. | .length .. | .bufLen .. | .bufField .. | .strLen .. | .pureOpaque ..
  | .pureStore .. | .enumTag .. | .make .. | .array .. | .extract .. | .update .. | .strConst .. | .strEq .. => true
  | _ => false

structure Checked (d : EnumSwitch) (p : Code) : Prop where
  distinct : 0 ≠ d.fallback
  fits : d.arities.length ≤ 2^d.width
  table : covers d.fallback 0 d.arities d.cases = true
  exclusive : ∀ j k b, d.cases.lookup j = some b → d.cases.lookup k = some b → j = k
  load : At p ⟨d.id,0,0⟩ (.copy (.reg d.load) (.slot d.param) false)
  save : At p ⟨d.id,0,1⟩ (.copy (.slot d.temp) (.reg d.load) false)
  reload : At p ⟨d.id,0,2⟩ (.copy (.reg d.reload) (.slot d.temp) false)
  tag : At p ⟨d.id,0,3⟩ (.enumTag d.discr d.width d.decl d.reload)
  switch : At p ⟨d.id,0,4⟩ (.switch d.discr d.cases d.fallback)
  body : ∀ b pc i, b ≠ 0 → b ≠ d.fallback → fetch p ⟨d.id,b,pc⟩ = some i → d.allowed b pc i.action

-- The proposed coordinates carry no authority. Check them against the
-- linked image, including the nominal layout and every incoming jump.
def validate (d : EnumSwitch) (p : Image) : Bool :=
  let reverse := d.cases.map Prod.swap
  decide (p.entry = d.id ∧ p.enumInput = some (d.param,d.decl,d.arities) ∧
    2 ≤ d.arities.length ∧ 0 ≠ d.fallback ∧ d.temp ≠ d.param ∧
    At p.code ⟨d.id,0,0⟩ (.copy (.reg d.load) (.slot d.param) false) ∧
    At p.code ⟨d.id,0,1⟩ (.copy (.slot d.temp) (.reg d.load) false) ∧
    At p.code ⟨d.id,0,2⟩ (.copy (.reg d.reload) (.slot d.temp) false) ∧
    At p.code ⟨d.id,0,3⟩ (.enumTag d.discr d.width d.decl d.reload) ∧
    At p.code ⟨d.id,0,4⟩ (.switch d.discr d.cases d.fallback) ∧
    d.arities.length ≤ 2^d.width) &&
  (fetch p.code ⟨d.id,d.fallback,0⟩).any (fun i => decide (i.action = .trap 8 ∧ i.origin = none)) &&
  covers d.fallback 0 d.arities d.cases &&
  d.cases.all (fun (k,b) => decide (reverse.lookup b = some k)) &&
  p.code.all fun (k,i) =>
    if k.definition = d.id ∧ k.block ≠ 0 ∧ k.block ≠ d.fallback then d.allowed k.block k.pc i.action
    else true

theorem validated {d : EnumSwitch} {p : Image} (ok : d.validate p = true) :
    p.entry = d.id ∧ p.enumInput = some (d.param,d.decl,d.arities) ∧ d.Checked p.code := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨id,input,_,ne,_,a,b,c,e,f,fit⟩,_⟩,table⟩,rev⟩,body⟩ := ok
  refine ⟨id,input,ne,fit,table,?_,a,b,c,e,f,?_⟩
  · intro j k dest x y
    exact Option.some.inj ((rev (j,dest) (member x)).symm.trans (rev (k,dest) (member y)))
  · intro block pc i nz different hit
    have h := body (⟨d.id,block,pc⟩,i) (member hit)
    rw [ite_eq_left (And.intro rfl (And.intro nz different))] at h
    exact h

-- Once a binding instruction has run, the scrutinee need not be live.
-- Only pc zero of a switch successor carries this fact.
structure After (d : EnumSwitch) (s : State) : Prop where
  id : s.id = d.id
  outside : s.frame.block ≠ 0
  safe : s.frame.block ≠ d.fallback
  active : ∀ k, s.frame.pc = 0 → d.cases.lookup k = some s.frame.block →
    ∃ fields, s.frame.get (.slot d.temp) = some (.variant d.decl k fields) ∧
      nth d.arities k = some fields.length

theorem After.write {d : EnumSwitch} {s : State} (a : d.After s) :
    d.After (s.write dst v kill) :=
  ⟨a.id,a.outside,a.safe,fun _ bad => nomatch bad⟩

inductive Keeps (d : EnumSwitch) (s : State) (m : Memory) : Packets.Op (.run s) → Prop where
  | tick {t : State} (after : d.After t) (same : t.saved = s.saved) : Keeps d s m (.tick (.run t) m)
  | assign {dst : Loc} {width : Nat} : Keeps d s m (.assign dst width)

theorem field_exists {α : Type} {xs : List α} (lt : i < xs.length) : ∃ v, nth xs i = some v := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x,rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem binding {d : EnumSwitch} {s : State} {decl : Nat} (a : d.After s)
    (ok : d.allowed s.frame.block s.frame.pc (.variantRead dst decl src k field bytes)) :
    ∃ v, projectField s src [(.variant decl k,field)] = some v := by
  cases src <;> try contradiction
  obtain ⟨coordinates,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pc,rfl,rfl,edge⟩ := of_decide_eq_true coordinates
  obtain ⟨n,size,lt⟩ := (Option.any_eq_true ..).mp valid
  obtain ⟨fields,live,arity⟩ := a.active k pc edge
  cases size.symm.trans arity
  obtain ⟨v,h⟩ := field_exists (xs := fields) (of_decide_eq_true lt)
  exact ⟨v,by simp [projectField,live,Datum.readPath,Form.unpack,show Wire.itemAt fields field = some v from h]⟩

theorem Checked.keeps {d : EnumSwitch} {s : State} {w : World} (v : d.Checked p) (a : d.After s)
    (hit : fetch p (point s) = some i) (live : interior s w.memory i.action) :
    d.Keeps s w.memory (dispatch p (.run s,w)) := by
  have ok := v.body _ _ i a.outside a.safe (by simpa only [point,a.id] using hit)
  simp only [dispatch,hit]
  cases h : i.action <;> rw [h] at ok live <;> simp only [execute,h]
  case variantRead =>
    obtain ⟨v,h⟩ := binding a ok
    rw [h]
    exact .tick a.write rfl
  case jump =>
    obtain ⟨good,away⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nz,ne⟩ := of_decide_eq_true good
    refine .tick ⟨a.id,nz,ne,fun k _ edge => ?_⟩ rfl
    exact False.elim (bne_iff_ne.mp (List.all_eq_true.mp away (k,_) (member edge)) rfl)
  case drop => exact .tick ⟨a.id,a.outside,a.safe,fun _ bad => nomatch bad⟩ rfl
  case copy | fp | simd | complement | negWrap | cast | fill | length | bufLen | bufField | binary
    | make | array | extract | update | enumTag | strLen | strEq | baked =>
    obtain ⟨_,eq⟩ := live
    rw [eq]
    exact .tick a.write rfl
  all_goals first | exact .assign | exact .tick a.write rfl | exact False.elim (Bool.false_ne_true ok) | exact False.elim live

-- As for Body.Prefix, v31 operand typing is required before each
-- non-return instruction. It supplies no active-variant premise.
inductive Prefix (p : Code) : State → World → State → World → Prop where
  | here : Prefix p s w s w
  | step {s : State} {w : World} (hit : fetch p (point s) = some i)
      (live : interior s w.memory i.action) (next : Step (dispatch p) (.run s,w) (.run t,z))
      (rest : Prefix p t z u y) : Prefix p s w u y

def SafeFrom (d : EnumSwitch) (p : Code) (s : State) (w : World) :=
  ∀ t z, Prefix p s w t z → t.frame.block ≠ d.fallback ∧
    ∀ i, fetch p (point t) = some i → interior t z.memory i.action →
      Framed t z.memory (dispatch p (.run t,z))

theorem Checked.tail {d : EnumSwitch} (v : d.Checked p) (a : d.After s) :
    d.SafeFrom p s w := by
  intro t z run
  have endAt : d.After t := by
    induction run with
    | here => exact a
    | step hit live next _ ih =>
      apply ih
      have kept := v.keeps a hit live
      unfold Step at next
      generalize dispatch p _ = pkt at kept next
      cases kept with
      | tick after _ =>
        obtain ⟨_,h⟩ := next
        cases h
        exact after
      | assign =>
        obtain ⟨_,h⟩ := next
        cases h
        exact a.write
  refine ⟨endAt.safe,fun i hit live => ?_⟩
  have kept := v.keeps endAt hit live
  generalize dispatch p _ = pkt at kept ⊢
  cases kept with
  | tick after same => exact .tick ⟨after.id.trans endAt.id.symm,same,rfl⟩
  | assign => exact .assign

theorem before {d : EnumSwitch} {s t : State} {w : World}
    (safe : s.frame.block ≠ d.fallback) (id : t.id = s.id) (stack : t.saved = s.saved)
    (op : dispatch p (.run s,w) = Packets.Op.tick (.run t) w.memory)
    (rest : d.SafeFrom p t w) : d.SafeFrom p s w := by
  intro u z run
  cases run with
  | here => exact ⟨safe,fun _ _ _ => by rw [op]; exact .tick ⟨id,stack,rfl⟩⟩
  | step _ _ next later =>
    unfold Step at next
    rw [op] at next
    obtain ⟨_,eq⟩ := next
    cases eq
    exact rest _ _ later

theorem copy_step {s : State} {w : World} (op : At p (point s) (.copy dst src false))
    (get : s.frame.get src = some value) :
    dispatch p (.run s,w) = Packets.Op.tick (.run (s.write dst value)) w.memory := by
  obtain ⟨i,hit,act⟩ := Option.map_eq_some_iff.mp op
  simp only [dispatch,hit,execute,act,get]
  rfl

theorem Checked.sound {d : EnumSwitch} {args : Values} {fields : List Datum} (v : d.Checked p)
    (input : args (.slot d.param) = some (.variant d.decl k fields))
    (typed : nth d.arities k = some fields.length) (w : World) :
    d.SafeFrom p ⟨d.id,⟨0,0,args⟩,[]⟩ w := by
  obtain ⟨lt,b,edge,nz,ne⟩ := covered v.table typed
  rw [Nat.zero_add] at edge
  let x := Datum.variant d.decl k fields
  let s : State := ⟨d.id,⟨0,0,args⟩,[]⟩
  let a := s.write (.reg d.load) x
  let u := a.write (.slot d.temp) x
  let r := u.write (.reg d.reload) x
  let t := write r d.discr k
  have stored : ∀ (s : State) dst, (s.write dst x).frame.get dst = some x :=
    fun _ _ => by simp [Stack.write,Frame.write]
  have tag : readTag r d.decl d.reload d.width = some k := by
    have fits := Nat.lt_of_lt_of_le lt v.fits
    simp [readTag,r,x,fits,Stack.write,Frame.write,guard]
  have discr : word t d.discr = some k := by simp [t,word,write,Stack.write,Frame.write]
  refine before (t := a) v.distinct rfl rfl (copy_step v.load input) ?_
  refine before (t := u) v.distinct rfl rfl (copy_step v.save (stored s _)) ?_
  refine before (t := r) v.distinct rfl rfl (copy_step v.reload (stored a _)) ?_
  refine before (t := t) v.distinct rfl rfl ?_ ?_
  · obtain ⟨i,hit,act⟩ := Option.map_eq_some_iff.mp v.tag
    change fetch p (point r) = some i at hit
    simp only [dispatch,hit,execute,act,tag]; rfl
  refine before (t := t.goto b) v.distinct rfl rfl ?_ ?_
  · obtain ⟨i,hit,act⟩ := Option.map_eq_some_iff.mp v.switch
    change fetch p (point t) = some i at hit
    simp only [dispatch,hit,execute,act,discr,edge]; rfl
  apply v.tail
  refine ⟨rfl,nz,ne,fun j _ other => ?_⟩
  have eq := v.exclusive j k b other edge
  subst j
  exact ⟨fields,by simp [t,r,u,Stack.goto,Frame.goto,write,Stack.write,Frame.write,x],typed⟩

def check (d : EnumSwitch) (src : List Nat) : Bool := (decode src).any d.validate

theorem sound {d : EnumSwitch} {args : Values} {fields : List Datum}
    (ok : d.check src = true) (input : args (.slot d.param) = some (.variant d.decl k fields))
    (typed : nth d.arities k = some fields.length) (w : World) :
    ∃ p, decode src = some p ∧ p.enumInput = some (d.param,d.decl,d.arities) ∧
      d.SafeFrom p.code ⟨p.entry,⟨0,0,args⟩,[]⟩ w := by
  obtain ⟨p,hp,valid⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨id,layout,checked⟩ := validated valid
  refine ⟨p,hp,layout,?_⟩
  rw [id]
  exact checked.sound input typed w

-- For a by-value parameter the wire declaration supplies every arity.
-- A tag in range needs no premise about a payload or a borrowed field.
theorem copied_arity {layout : EnumLayout}
    (ok : EnumRole.copied.entry layout paramKind savedKind = true) (lt : k < layout.variants.length) :
    nth (layout.variants.map List.length) k = some 0 := by
  have empty : layout.variants.all List.isEmpty = true := (Bool.and_eq_true_iff.mp ok).2
  clear ok
  generalize layout.variants = vs at *
  induction vs generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons v vs ih =>
    simp only [List.all_cons,Bool.and_eq_true,List.isEmpty_iff] at empty
    cases k with
    | zero => rw [empty.1]; rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ lt) empty.2

theorem copied_sound {d : EnumSwitch} {layout : EnumLayout} {args : Values}
    (ok : d.check src = true) (byValue : EnumRole.copied.entry layout paramKind savedKind = true)
    (shape : d.arities = layout.variants.map List.length)
    (input : args (.slot d.param) = some (.variant d.decl k []))
    (lt : k < layout.variants.length) (w : World) :
    ∃ p, decode src = some p ∧ p.enumInput = some (d.param,d.decl,d.arities) ∧
      d.SafeFrom p.code ⟨p.entry,⟨0,0,args⟩,[]⟩ w := by
  apply sound ok input _ w
  rw [shape]
  exact copied_arity byValue lt

end EnumSwitch
end Oath.BIR.Generic.V31
