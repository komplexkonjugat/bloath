import Oath.BIR.Generic.Decode
import Oath.BIR.Generic.Elimination

/- A request names the original definition, physical frame, instruction,
   operands, origin and every half-open field. The reader recovers those
   facts again. The byte comparison covers the entire envelope, including
   metadata that is immaterial to execution. -/
namespace Oath.BIR.Generic.Batch
open V31
set_option backward.match.sparseCases false

structure Request where
  site : Site
  frame : Nat
  check : Check
  origin : Origin
  fields : List Wire.Span

def sites (rs : List Request) := rs.map Request.site
def offsets (rs : List Request) := rs.flatMap fun r => r.fields.map Wire.Span.first

def Coordinates (r : Request) (f : V31.Range) (i : Instruction) (size : Nat) :=
  f.id = r.site.definition ∧ i.frame = r.frame ∧ f.first ≤ i.first ∧ i.first < i.stop ∧
  i.stop ≤ f.stop ∧ f.stop ≤ size ∧ i.action = .guard r.check .checked ∧
  i.origin = r.origin ∧ i.fields = r.fields ∧ r.fields.map Wire.Span.role = r.check.roles ∧
  r.fields.Pairwise (fun a b => a.stop ≤ b.first)

def Mark (r : Request) (i : Instruction) (src dst : List Nat) (s : Wire.Span) :=
  i.first ≤ s.first ∧ s.stop = s.first+1 ∧ s.stop ≤ i.stop ∧
  nth src s.first = some r.check.tags.1 ∧ nth dst s.first = some r.check.tags.2

instance (r f i n) : Decidable (Coordinates r f i n) := by unfold Coordinates; infer_instance
instance (r i src dst s) : Decidable (Mark r i src dst s) := by unfold Mark; infer_instance

def recover (p : Image) (src dst : List Nat) (r : Request) :=
  (nth p.frames r.frame).any fun f =>
    (fetch p.code r.site).any fun i =>
      decide (Coordinates r f i src.length) && r.fields.all fun s => decide (Mark r i src dst s)

def Located (p : Image) (src dst : List Nat) (r : Request) :=
  ∃ f i, nth p.frames r.frame = some f ∧ fetch p.code r.site = some i ∧
    Coordinates r f i src.length ∧ ∀ s ∈ r.fields, Mark r i src dst s

theorem recovered (ok : recover p src dst r = true) : Located p src dst r := by
  obtain ⟨f,hf,h⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨i,hi,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨f,i,hf,hi,of_decide_eq_true a,fun s mem => of_decide_eq_true (List.all_eq_true.mp b s mem)⟩

def scan (allowed : List Nat) : Nat → List Nat → List Nat → Bool
  | _,[],[] => true
  | k,a::src,b::dst =>
    (decide (a = b) || allowed.any (fun n => decide (n = k))) && scan allowed (k+1) src dst
  | _,_,_ => false

theorem scanned {start : Nat} (h : scan xs start src dst = true) :
    src.length = dst.length ∧ ∀ k, start+k ∉ xs → nth src k = nth dst k := by
  induction src generalizing start dst with
  | nil =>
    cases dst with
    | nil => exact ⟨rfl,fun _ _ => rfl⟩
    | cons => contradiction
  | cons a src ih =>
    cases dst with
    | nil => contradiction
    | cons b dst =>
      obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨len,elsewhere⟩ := ih rest
      refine ⟨congrArg Nat.succ len,?_⟩
      intro k other
      cases k with
      | zero =>
        rcases Bool.or_eq_true_iff.mp here with eq | inside
        · rw [of_decide_eq_true eq]; rfl
        · obtain ⟨j,mem,e⟩ := List.any_eq_true.mp inside
          exact False.elim (other (of_decide_eq_true e ▸ mem))
      | succ k =>
        exact elsewhere k (by rw [Nat.succ_add]; exact other)

def distinct (rs : List Request) :=
  (sites rs).Pairwise (· ≠ ·) ∧ (offsets rs).Pairwise (· ≠ ·)

instance (rs) : Decidable (distinct rs) := by unfold distinct; infer_instance

def candidate (p : Image) (rs : List Request) :=
  {p with code := rewrite p.code (sites rs)}

def validate (rs : List Request) (src dst : List Nat) : Bool :=
  (V31.decode src).any fun p =>
    decide (distinct rs) && rs.all (recover p src dst) && scan (offsets rs) 0 src dst &&
      decide (V31.decode dst = some (candidate p rs))

structure Exact (p : Image) (rs : List Request) (src dst : List Nat) : Prop where
  disjoint : distinct rs
  located : ∀ r ∈ rs, Located p src dst r
  length : src.length = dst.length
  elsewhere : ∀ k, k ∉ offsets rs → nth src k = nth dst k

theorem validated (h : validate rs src dst = true) :
    ∃ p, V31.decode src = some p ∧ V31.decode dst = some (candidate p rs) ∧ Exact p rs src dst := by
  obtain ⟨p,hp,h⟩ := (Option.any_eq_true ..).mp h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨disjoint,aligned⟩,literal⟩,image⟩ := h
  obtain ⟨len,other⟩ := scanned literal
  exact ⟨p,hp,image,disjoint,fun r m => recovered (aligned r m),len,
    fun k outside => other k (by rw [Nat.zero_add]; exact outside)⟩

theorem Exact.changed (h : Exact p rs src dst) (mem : r ∈ rs) :
    ∀ s ∈ r.fields, nth src s.first ≠ nth dst s.first := by
  obtain ⟨_,_,_,_,_,marks⟩ := h.located r mem
  intro s hs
  obtain ⟨_,_,_,a,b⟩ := marks s hs
  rw [a,b]
  cases r.check with
  | arithmetic _ _ op _ _ => cases op <;> simp [Check.tags,Arithmetic.tags]
  | _ => simp [Check.tags]

-- The mode is the only changing byte. The operands, ownership,
-- origin and any take flag survive the edit.
theorem Exact.oneBound (h : Exact p [r] src dst)
    (kind : r.check matches .bufGet .. | .bufSet .. | .bufPop .. | .strByte ..) :
    ∃ k, r.fields = [⟨k,k+1,.bounds⟩] ∧ nth src k = some 0 ∧ nth dst k = some 1 ∧
      ∀ j, j ≠ k → nth src j = nth dst j := by
  obtain ⟨_,_,_,_,coords,marks⟩ := h.located r (.head _)
  have roles : r.check.roles = [.bounds] := by
    cases e : r.check <;> simp [e,Check.roles] at kind ⊢
  obtain ⟨_,_,_,_,_,_,_,_,_,fields,_⟩ := coords
  obtain ⟨s,hs,hr⟩ := List.map_eq_singleton_iff.mp (fields.trans roles)
  obtain ⟨_,stop,_,before,after⟩ := marks s (by rw [hs]; exact .head _)
  have tags : r.check.tags = (0,1) := by
    cases e : r.check <;> simp [e,Check.tags] at kind ⊢
  rw [tags] at before after
  refine ⟨s.first,?_,before,after,fun j ne => h.elsewhere j ?_⟩
  · rw [hs,← stop,← hr]
  · simp [offsets,hs,ne]

theorem Exact.buffer (h : Exact p [r] src dst)
    (kind : r.check matches .bufGet .. | .bufSet .. | .bufPop ..) :
    ∃ k, r.fields = [⟨k,k+1,.bounds⟩] ∧ nth src k = some 0 ∧ nth dst k = some 1 ∧
      ∀ j, j ≠ k → nth src j = nth dst j :=
  h.oneBound (by cases e : r.check <;> simp [e] at kind ⊢)

theorem Exact.strByte (h : Exact p [r] src dst) (kind : r.check = .strByte d srcReg ix) :
    ∃ k, r.fields = [⟨k,k+1,.bounds⟩] ∧ nth src k = some 0 ∧ nth dst k = some 1 ∧
      ∀ j, j ≠ k → nth src j = nth dst j :=
  h.oneBound (by rw [kind])

theorem scan_permute {xs ys : List Nat} (order : xs.Perm ys) (k : Nat) (src dst : List Nat) :
    scan xs k src dst = scan ys k src dst := by
  induction src generalizing k dst with
  | nil => cases dst <;> rfl
  | cons a tail ih =>
    cases dst with
    | nil => rfl
    | cons b more => simp only [scan,order.any_eq,ih]

theorem permute {rs ts : List Request} (order : rs.Perm ts) (src dst : List Nat) :
    validate rs src dst = validate ts src dst := by
  have ks : (sites rs).Perm (sites ts) := order.map _
  have os : (offsets rs).Perm (offsets ts) := order.flatMap_right _
  have same (p : Image) : candidate p rs = candidate p ts := by
    unfold candidate
    rw [same_set p.code (fun _ => ks.mem_iff)]
  have disjoint : distinct rs ↔ distinct ts := and_congr ks.nodup_iff os.nodup_iff
  unfold validate
  cases V31.decode src with
  | none => rfl
  | some p => simp only [Option.any_some,disjoint,order.all_eq,scan_permute os,same]

def Authorized (p : Code) (rs : List Request) (entry : Config) :=
  ∀ r ∈ rs, ∀ s w, ReachableAt p entry r.site s w → Precondition r.check s w.memory

-- No guard at the very next instruction can rely on a frame surviving
-- an open request. One legal reply clears every register and slot.
theorem request_refuses_next (seen : Reachable p entry (.run s,w))
    (req : dispatch p (.run s,w) = Packets.Op.request payload)
    (mem : r ∈ rs) (next : point (advance s) = r.site) : ¬ Authorized p rs entry := by
  let empty : Values := fun _ => none
  let reply : Reply := ⟨.resume empty,w.memory.heap,[],[]⟩
  let t : State := {s with frame := ⟨s.frame.block,s.frame.pc+1,empty⟩}
  let u : World := {w with history := .interaction (point s) payload []::w.history}
  have hit : Reachable p entry (.run t,u) := .step seen (request_step req reply)
  have missing (c : Check) : c.eval t u.memory = none := by cases c <;> rfl
  intro ok
  obtain ⟨_,h⟩ := ok r mem t u ⟨hit,next⟩
  rw [missing] at h
  contradiction

theorem Exact.safe (h : Exact p rs src dst) (auth : Authorized p.code rs entry) :
    Safe p.code (sites rs) entry := by
  intro k mem s w visit i c hit op
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,j,_,hj,coords,_⟩ := h.located r hr
  have original := coords.2.2.2.2.2.2.1
  cases Option.some.inj (hj.symm.trans hit)
  have eq := Action.guard.inj (op.symm.trans original)
  rw [eq.1]
  exact auth r hr s w visit

theorem sound (h : validate rs src dst = true)
    (auth : ∀ p, V31.decode src = some p → Authorized p.code rs entry) :
    ∃ p q, V31.decode src = some p ∧ V31.decode dst = some q ∧ Exact p rs src dst ∧
      q = candidate p rs ∧ Equivalent p.code q.code entry := by
  obtain ⟨p,hp,hq,exact⟩ := validated h
  exact ⟨p,_,hp,hq,exact,rfl,simultaneous (exact.safe (auth p hp))⟩

end Oath.BIR.Generic.Batch

namespace Oath.BIR.Generic.V31
set_option backward.match.sparseCases false

-- A body with partial instructions needs a proof at every visit, even
-- for a guard tagged Proved by the producer. The entry predicate is the
-- callee's parameter typing, independent of any particular caller.
def summarize (p : Code) (known : Summaries) : Code :=
  p.map fun (k,i) => (k,resolveCall known i)

def Body.resolved (b : Body) (known : Summaries) : Code := summarize b.code known

def Module.summaryCode (m : Module) : Code :=
  let candidates := m.eligible
  summarize m.image.code (closeCalls candidates candidates.length)

def invocation (id : Nat) (args : Values) (saved : List (Saved Datum)) (w : World) : Config :=
  (.run ⟨id,⟨0,0,args⟩,saved⟩,{w with memory := w.memory.enter})

structure Body.Verified (b : Body) (known : Summaries) (n : Nat) (typed : Values → Prop) : Prop where
  readOnly : b.readArity = some n
  closed : b.closed known
  checks : ∀ args, typed args → ∀ saved w k i, (k,i) ∈ b.code → ∀ c mode,
    i.action = .guard c mode → ∀ s u,
    ReachableAt (b.resolved known) (invocation b.id args saved w) k s u →
    Precondition c s u.memory

-- The automatic decoder uses just the zero-guard instance of this rule.
theorem verified_layer (mem : (g,n) ∈ closeCalls bodies (fuel+1)) (typed : Values → Prop) :
    ∃ b ∈ bodies, b.id = g ∧ b.Verified (closeCalls bodies fuel) n typed := by
  obtain ⟨b,hb,id,arity,closed,noGuards,_⟩ := call_layer mem
  exact ⟨b,hb,id,arity,closed,fun _ _ _ _ k i hi c mode guard =>
    False.elim (noGuards k i hi c mode guard)⟩

theorem Body.Verified.guard_step {b : Body} {mode : Bounds} (v : b.Verified known n typed) (input : typed args)
    (row : (k,i) ∈ b.code) (guard : i.action = .guard c mode)
    (visit : ReachableAt (b.resolved known) (invocation b.id args saved w) k s u) :
    ∃ t m, execute (b.resolved known) u.mode s u.memory (resolveCall known i) = .tick (.run t) m := by
  obtain ⟨⟨t,m⟩,ok⟩ := v.checks args input saved w k i row c mode guard s u visit
  have localOp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v.closed).2 (k,i) row
  refine ⟨t,m,?_⟩
  cases mode <;> simp [supported,resolveCall,guard,execute,checked,checked.resolve,ok] at localOp ⊢

-- Operand typing and ownership are prerequisites of the v31 reader.
-- In particular, a read-only function may store into its own array,
-- never through a loan from the caller. No guard bound is assumed here.
def interior (s : State) (m : Memory) : Action → Prop
  | .ret _ => False
  | .direct _ _ _ bindings _ => ∃ args, bindArgs s bindings = some args
  | .guard (.store slot _ _ t) _ => ∃ n a, t.storage = .owned n ∧
      s.frame.get (.slot slot) = some (.owned t.width n a)
  | .guard (.bufSet slot _ _ width shared) _ => shared = false ∧
      ∃ n a, s.frame.get (.slot slot) = some (.buffer (.word width) n a)
  | .copy _ x _ => ∃ v, s.frame.get x = some v
  | .fp _ op => ∃ v, op.eval s = some v
  | .simd _ t op _ => ∃ v, t.eval s op = some v
  | .complement _ w x => ∃ v, operand s w x = some v
  | .cast _ t _ x | .negWrap _ t x => ∃ v, operand s t.bits x = some v
  | .fill _ n x w => ∃ v, initializer s w n x = some v
  | .switch x .. => ∃ v, word s x = some v
  | .binary _ t tag x y => ∃ v, (do plain t tag (← word s x) (← word s y)) = some v
  | .length _ slot shape => ∃ a, view s m slot shape = some a
  | .bufLen _ slot ty shared | .bufField _ slot ty shared => ∃ a, bufferView s m slot ty shared = some a
  | .make _ _ args => ∃ vs, gather s args = some vs
  | .array _ width args => ∃ v, arrayArgs s width args = some v
  | .baked _ c => ∃ v, c.eval = some v
  | .extract _ src path => ∃ v, projectField s src path = some v
  | .update slot src path _ => ∃ v, updateField s slot src path = some v
  | .enumTag _ width decl x => ∃ k, readTag s decl x width = some k
  | .strLen _ x => ∃ xs, text s x = some xs
  | .strEq _ x y => ∃ b, sameText s x y = some b
  | .branch x .. => word s x = some 0 ∨ word s x = some 1
  | _ => True

inductive Framed (s : State) (m : Memory) : Packets.Op (.run s) → Prop where
  | tick {t : State} {u : Memory} (same : t.id = s.id ∧ t.saved = s.saved ∧ u = m) :
      Framed s m (.tick (.run t) u)
  | assign : Framed s m (.assign d width)

theorem guard_frame {c : Check} {mode : Bounds} (ok : c.eval s m = some (.ok (t,u)))
    (operands : interior s m (.guard c mode)) :
    t.id = s.id ∧ t.saved = s.saved ∧ u = m := by
  cases c
  case arithmetic d t op x y =>
    simp [Check.eval,Option.bind_eq_some_iff] at ok
    obtain ⟨a,_,b,_,_,ok⟩ := ok
    cases h : calculate t op a b <;> simp [h,Except.map] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨rfl,rfl,rfl⟩
  case store slot ix src shape =>
    obtain ⟨w,storage⟩ := shape
    obtain ⟨n,a,rfl,own⟩ := operands
    by_cases small : n < 2^64
    · simp [Check.eval,view,own,guard,small,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,ok⟩ := ok
      split at ok <;> cases ok <;> exact ⟨rfl,rfl,rfl⟩
    · simp [Check.eval,view,own,guard,small] at ok
      contradiction
  case load _ _ _ shape =>
    simp [Check.eval,Option.bind_eq_some_iff] at ok
    obtain ⟨a,_,i,_,ok⟩ := ok
    by_cases hit : i < a.size
    · by_cases raw : a.read i < 2^shape.width
      · simp [readAt,hit,guard,raw] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ⟨rfl,rfl,rfl⟩
      · simp [readAt,hit,guard,raw] at ok
        contradiction
    · simp [readAt,hit] at ok
  case bufGet =>
    simp [Check.eval,Option.bind_eq_some_iff] at ok
    obtain ⟨a,_,i,_,ok⟩ := ok
    split at ok
    · cases h : a.read i <;> simp [h,Option.bind_eq_some_iff] at ok
      obtain ⟨_,rfl,rfl⟩ := ok
      exact ⟨rfl,rfl,rfl⟩
    · cases ok
  case bufSet =>
    obtain ⟨rfl,n,a,live⟩ := operands
    by_cases small : n < 2^64
    · simp [Check.eval,bufferView,live,guard,small,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,ok⟩ := ok
      split at ok <;> cases ok <;> exact ⟨rfl,rfl,rfl⟩
    · simp [Check.eval,bufferView,live,guard,small] at ok
      contradiction
  case bufPop =>
    simp [Check.eval,Option.bind_eq_some_iff] at ok
    obtain ⟨n,a,_,ok⟩ := ok
    by_cases empty : n = 0
    · simp [empty] at ok
    · cases h : a (n-1) <;> simp [empty,h,Option.bind_eq_some_iff] at ok
      obtain ⟨_,rfl,rfl⟩ := ok
      exact ⟨rfl,rfl,rfl⟩
  case strByte =>
    simp [Check.eval,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,ok⟩ := ok
    split at ok <;> cases ok <;> exact ⟨rfl,rfl,rfl⟩

theorem Body.Verified.frame_step {b : Body} {u : World} (v : b.Verified known n typed) (input : typed args)
    (row : (k,i) ∈ b.code) (operands : interior s u.memory i.action)
    (visit : ReachableAt (b.resolved known) (invocation b.id args saved w) k s u) :
    Framed s u.memory (execute (b.resolved known) u.mode s u.memory (resolveCall known i)) := by
  have localOp : supported known i = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp v.closed).2 (k,i) row
  cases op : i.action with
  | guard c mode =>
    obtain ⟨⟨t,m⟩,ok⟩ := v.checks args input saved w k i row c mode op s u visit
    rw [op] at operands
    have same := guard_frame ok operands
    cases mode <;> simp [supported,resolveCall,op,execute,checked,checked.resolve,ok] at localOp ⊢
    all_goals exact .tick same
  | direct =>
    simp only [supported,op] at localOp
    simp only [resolveCall,op,of_decide_eq_true localOp,ite_true,execute]
    exact .assign
  | branch =>
    rw [op] at operands
    rcases operands with h | h <;> simp only [resolveCall,op,execute,h] <;> exact .tick ⟨rfl,rfl,rfl⟩
  | copy | fp | simd | complement | negWrap | cast | fill | switch | length | bufLen | bufField | binary
  | make | array | extract | update | enumTag | strLen | strEq | baked =>
    rw [op] at operands
    obtain ⟨_,h⟩ := operands
    simp only [resolveCall,op,execute,h]
    exact .tick ⟨rfl,rfl,rfl⟩
  | pureOpaque | pureStore => simp only [resolveCall,op,execute]; exact .assign
  | _ => simp [supported,op,interior,resolveCall,execute] at localOp operands ⊢ <;> exact .tick ⟨rfl,rfl,rfl⟩

theorem Framed.next {s t : State} {u z : World} {pkt : Packets.Op (.run s)}
    (frame : Framed s u.memory pkt) (r : Packets.Answer pkt)
    (step : Packets.machine.next (i := (.run s,u)) pkt r = (.run t,z)) :
    t.id = s.id ∧ t.saved = s.saved ∧ z = u := by
  cases frame with
  | tick same =>
    change (Control.run _,{u with memory := _}) = (Control.run t,z) at step
    simp only [Prod.mk.injEq,Control.run.injEq] at step
    obtain ⟨rfl,rfl⟩ := step
    exact ⟨same.1,same.2.1,by rw [same.2.2]⟩
  | assign =>
    change (Control.run _,u) = (Control.run t,z) at step
    simp only [Prod.mk.injEq,Control.run.injEq] at step
    obtain ⟨rfl,rfl⟩ := step
    exact ⟨rfl,rfl,rfl⟩

-- Any finite prefix before return, with ordinary v31 operand typing.
-- The steps are those of the machine. Neither the saved caller nor the
-- world is constrained in the step constructor.
inductive Body.Prefix (b : Body) (known : Summaries) (args : Values)
    (saved : List (Saved Datum)) (w : World) : State → World → Prop where
  | start : b.Prefix known args saved w ⟨b.id,⟨0,0,args⟩,saved⟩ {w with memory := w.memory.enter}
  | step {s : State} {u : World} {i t z} (prior : b.Prefix known args saved w s u)
      (row : (point s,i) ∈ b.code)
      (hit : fetch (b.resolved known) (point s) = some (resolveCall known i))
      (operands : interior s u.memory i.action)
      (next : Step (dispatch (b.resolved known)) (.run s,u) (.run t,z)) :
      b.Prefix known args saved w t z

theorem Body.Verified.prefix_frame {b : Body} (v : b.Verified known n typed) (input : typed args)
    (run : b.Prefix known args saved w t z) :
    Reachable (b.resolved known) (invocation b.id args saved w) (.run t,z) ∧
      t.id = b.id ∧ t.saved = saved ∧ z = {w with memory := w.memory.enter} := by
  induction run with
  | start => exact ⟨.start,rfl,rfl,rfl⟩
  | @step s u i t z _ row hit operands next ih =>
    have frame : Framed s u.memory (dispatch (b.resolved known) (.run s,u)) := by
      simp only [dispatch,hit]
      exact v.frame_step input row operands ⟨ih.1,rfl⟩
    refine ⟨.step ih.1 next,?_⟩
    obtain ⟨r,eq⟩ := next
    obtain ⟨id,stack,world⟩ := frame.next r eq
    exact ⟨id.trans ih.2.1,stack.trans ih.2.2.1,world.trans ih.2.2.2⟩

-- Every typed return after such a prefix is covered by one summary
-- step. No equation about the result or termination is needed.
theorem verified_return {b : Body} {s child : State} {u : World} {bindings : List Binding}
    {parent : Summaries}
    (verified : b.Verified known bindings.length typed) (input : typed args)
    (call : i.action = .direct dst width b.id bindings bytes)
    (found : parent.lookup b.id = some bindings.length)
    (hit : fetch p (point s) = some (resolveCall parent i))
    (run : b.Prefix known args (⟨s.id,s.frame,dst⟩::s.saved) w child u)
    (endAt : fetch (b.resolved known) (point child) = some ret)
    (last : ret.action = .ret r) (result : child.frame.get (.reg r) = some v)
    (fits : Packets.result width v = v) :
    let suspended := Saved.mk s.id s.frame dst
    let next := suspended.resume s.saved v
    Step (dispatch (b.resolved known)) (.run child,u) (.run next,w) ∧
      Step (dispatch p) (.run s,w) (.run next,w) ∧
      ∀ x, x ≠ .reg dst → next.frame.get x = s.frame.get x := by
  intro suspended next
  have op : (resolveCall parent i).action = .pureOpaque dst width := by
    simp only [resolveCall,call,found,ite_true]
  obtain ⟨step,_,same⟩ := call_frame hit op w v fits
  obtain ⟨_,_,stack,world⟩ := verified.prefix_frame input run
  refine ⟨?_,step,same⟩
  have resume : dispatch (b.resolved known) (.run child,u) = Packets.Op.tick (.run next) w.memory := by
    simp only [dispatch,endAt]
    simp only [execute,last,result,stack,world]
    rfl
  unfold Step
  rw [resume]
  subst u
  exact ⟨(),rfl⟩

end Oath.BIR.Generic.V31
