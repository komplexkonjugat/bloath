import OathKernel.GraphCheck.Batch
import OathKernel.GraphCheck.Readout

namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 1100000

structure State where
  scopes : Scopes := #[]
  keys : List Key := []
  edges : Nat := 0
  batch : Batch := {}

def State.start (q : Payloads) : State := {batch := {rest := q}}

def repeated (ks : List Key) (k : Key) := ks.any (fun x => decide (k = x))

def nextPart (a : State) (p : Part) : Option State :=
  let i := a.scopes.size
  let edges := a.edges + p.deps.length
  let ticks := a.batch.ticks + scopeTicks i p
  let key := p.key a.keys
  if i < moduleCap ∧ edges ≤ edgeCap ∧ 0 < p.frames.length ∧
      p.frames.length ≤ frameCap ∧ ticks ≤ workCap ∧ repeated a.keys key = false then
    (newScope a.scopes p.deps).bind fun s =>
      (p.frames.foldlM (addFrame i s) {a.batch with ticks := ticks}).map fun b =>
        ⟨a.scopes.push s,key::a.keys,edges,b⟩
  else none

structure Invariant (a : State) : Prop where
  good : Good a.batch
  modules : a.scopes.size ≤ moduleCap
  edges : a.edges ≤ edgeCap
  earlier : Earlier a.scopes
  distinct : a.keys.Nodup

structure Added (a b : State) (p : Part) (s : Scope) (xs : List Vertex) : Prop where
  nonempty : 0 < p.frames.length
  order : Postorder a.scopes p.deps s
  scopes : b.scopes = a.scopes.push s
  keys : b.keys = remember a.keys p
  edges : b.edges = a.edges + p.deps.length
  localFrames : Appended {a.batch with ticks := a.batch.ticks + scopeTicks a.scopes.size p}
    b.batch a.scopes.size s p.frames xs

inductive Assembly : State → List Part → State → Prop where
  | nil {a} : Assembly a [] a
  | cons {a b c p ps s xs} :
      Added a b p s xs → Invariant b → Assembly b ps c → Assembly a (p::ps) c

variable {a b c : State} {p : Part} {ps : List Part} {q : Payloads} {budget : Nat}

theorem repeated_iff {ks : List Key} {k : Key} : repeated ks k = true ↔ k ∈ ks := by
  simp only [repeated,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,m,e⟩ => e.symm ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem initial (q : Payloads) : Invariant (State.start q) := by
  refine ⟨⟨Registry.initial,Nat.zero_le _,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩,
    Nat.zero_le _,Nat.zero_le _,?_,List.nodup_nil⟩
  intro i s e
  change (#[] : Scopes)[i]? = some s at e
  simp at e

theorem nextPart_step (ok : Invariant a) (e : nextPart a p = some b) :
    Invariant b ∧ ∃ s xs, Added a b p s xs := by
  unfold nextPart at e
  dsimp only at e
  split at e
  next limits =>
    obtain ⟨count,edges,nonempty,_,work,fresh⟩ := limits
    obtain ⟨s,scope,rest⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨u,more,rfl⟩ := Option.map_eq_some_iff.mp rest
    have start : Good {a.batch with ticks := a.batch.ticks + scopeTicks a.scopes.size p} :=
      ⟨ok.good.replay,ok.good.count,ok.good.dense,ok.good.nodes,work⟩
    obtain ⟨done,xs,added⟩ := addFrames_step start more
    obtain ⟨order,_,future⟩ := scope_ok ok.earlier scope
    refine ⟨⟨done,?_,edges,future,List.nodup_cons.mpr ⟨?_,ok.distinct⟩⟩,
      s,xs,nonempty,order,rfl,rfl,rfl,added⟩
    · change (a.scopes.push s).size ≤ _
      rw [Array.size_push]; exact count
    intro old
    have same := repeated_iff.mpr old
    rw [fresh] at same
    contradiction
  contradiction

theorem build_steps (ok : Invariant a) (e : ps.foldlM nextPart a = some b) :
    Invariant b ∧ Assembly a ps b := by
  induction ps generalizing a with
  | nil => cases e; exact ⟨ok,.nil⟩
  | cons p ps ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨u,h,t⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨g,s,xs,added⟩ := nextPart_step ok h
    obtain ⟨final,built⟩ := ih g t
    exact ⟨final,.cons added g built⟩

def flatten (ps : List Part) := ps.flatMap Part.frames
def moduleWork : Nat → List Part → Nat
  | _,[] => 0
  | i,p::ps => scopeTicks i p + moduleWork (i+1) ps

theorem Assembly.account (h : Assembly a ps b) :
    ∃ vs, b.batch.reg.net.toList = a.batch.reg.net.toList ++ vs ∧
      vs.map Vertex.frame = flatten ps ∧ a.batch.rest = vs.map Vertex.proof ++ b.batch.rest ∧
      b.batch.rows = a.batch.rows + appendedRows vs ∧
      b.batch.ticks = a.batch.ticks + moduleWork a.scopes.size ps + appendedTicks vs ∧
      b.scopes.size = a.scopes.size + ps.length ∧
      b.edges = a.edges + (ps.map (fun p => p.deps.length)).sum ∧
      b.keys = ps.foldl remember a.keys := by
  induction h with
  | nil => exact ⟨[],by rw [List.append_nil],rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | @cons a v b p ps s xs added _ _ ih =>
    obtain ⟨ys,e,plan,payload,rows,time,count,edges,keys⟩ := ih
    have first := added.localFrames
    have net : v.batch.reg.net.toList = a.batch.reg.net.toList ++ xs := first.net
    have rest : a.batch.rest = xs.map Vertex.proof ++ v.batch.rest := first.proofs
    have size : v.batch.rows = a.batch.rows + appendedRows xs := first.count
    have tick : v.batch.ticks = a.batch.ticks + scopeTicks a.scopes.size p + appendedTicks xs :=
      first.work
    refine ⟨xs++ys,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [e,net,List.append_assoc]
    · rw [List.map_append,first.frames,plan]; rfl
    · rw [rest,payload,List.map_append,List.append_assoc]
    · rw [rows,size,Nat.add_assoc]
      simp only [appendedRows,List.map_append,List.sum_append]
    · rw [time,tick,added.scopes,Array.size_push,moduleWork]
      have eq : appendedTicks (xs++ys) = appendedTicks xs + appendedTicks ys := by
        rw [appendedTicks,List.map_append,List.sum_append]; rfl
      rw [eq,Nat.add_right_comm (a.batch.ticks + _),Nat.add_assoc a.batch.ticks,
        Nat.add_assoc _ (appendedTicks xs)]
    · rw [count,added.scopes,Array.size_push,List.length_cons,Nat.succ_add]; rfl
    · rw [edges,added.edges,List.map_cons,List.sum_cons,Nat.add_assoc]
    rw [keys,added.keys,List.foldl_cons]

def complete (a : State) :=
  match a.scopes[a.scopes.size-1]? with
  | none => false
  | some s => decide (s.order = List.range a.scopes.size)

-- Reserve the cost of the whole graph before the first local proof, even
-- when the caller uses the typed entry point without the wire reader.
def publicWork : Nat → List Part → Nat
  | _,[] => 0
  | i,p::ps => scopeTicks i p + (p.frames.map (fun f => frameTicks i f [])).sum +
      publicWork (i+1) ps

def price (ps : List Part) (q : Payloads) :=
  publicWork 0 ps + (q.map List.length).sum

def checkPlan (budget : Nat) (ps : List Part) (q : Payloads) : Option State :=
  if budget = 0 ∨ workCap < budget ∨ budget < price ps q then none else
  (ps.foldlM nextPart (State.start q)).bind fun b =>
    if b.batch.rest.isEmpty ∧ 0 < b.batch.reg.net.size ∧ b.batch.ticks = price ps q ∧
        complete b then some b else none

structure Verified (budget : Nat) (ps : List Part) (q : Payloads) (b : State) : Prop where
  valid : Invariant b
  order : Assembly (State.start q) ps b
  allModules : ∃ s, b.scopes[b.scopes.size-1]? = some s ∧ s.order = List.range b.scopes.size
  root : 0 < b.batch.reg.net.size
  reserved : b.batch.ticks = price ps q
  cost : b.batch.ticks ≤ budget ∧ budget ≤ workCap
  publicFrames : b.batch.reg.net.toList.map Vertex.frame = flatten ps
  payloads : b.batch.reg.net.toList.map Vertex.proof = q
  rows : b.batch.rows = appendedRows b.batch.reg.net.toList
  ticks : b.batch.ticks = moduleWork 0 ps + appendedTicks b.batch.reg.net.toList
  modules : b.scopes.size = ps.length
  edges : b.edges = (ps.map (fun p => p.deps.length)).sum
  keys : b.keys = ps.foldl remember []

theorem checkPlan_sound (ok : checkPlan budget ps q = some b) : Verified budget ps q b := by
  unfold checkPlan at ok
  split at ok
  · contradiction
  rename_i room
  have le : price ps q ≤ budget := Nat.le_of_not_lt (fun h => room (.inr (.inr h)))
  have lim : budget ≤ workCap := Nat.le_of_not_lt (fun h => room (.inr (.inl h)))
  obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  next done =>
    cases h
    obtain ⟨close,root,cost,last⟩ := done
    have empty := List.isEmpty_iff.mp close
    obtain ⟨good,built⟩ := build_steps (initial q) e
    obtain ⟨vs,seq,plan,rest,rows,ticks,mods,edges,keys⟩ := built.account
    change b.batch.reg.net.toList = [] ++ vs at seq
    rw [List.nil_append] at seq
    change q = _ at rest
    rw [empty,List.append_nil] at rest
    refine ⟨good,built,?_,root,cost,⟨cost ▸ le,lim⟩,by rw [seq,plan],by rw [seq,rest],?_,?_,?_,?_,?_⟩
    · unfold complete at last
      split at last
      · contradiction
      next s l => exact ⟨_,l,of_decide_eq_true last⟩
    · rw [rows,seq]; exact Nat.zero_add _
    · rw [ticks,seq]; exact congrArg (· + _) (Nat.zero_add _)
    · exact mods.trans (Nat.zero_add _)
    · exact edges.trans (Nat.zero_add _)
    exact keys
  contradiction

theorem checkPlan_run (ok : checkPlan budget ps q = some b) :
    ps.foldlM nextPart (State.start q) = some b := by
  unfold checkPlan at ok
  split at ok
  · contradiction
  obtain ⟨v,e,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · cases h; exact e
  contradiction

end OathKernel.GraphCheck
