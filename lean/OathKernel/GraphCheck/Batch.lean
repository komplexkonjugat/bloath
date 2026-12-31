import OathKernel.GraphCheck.Scope

/- The charges count logical work, independent of how much space a vector
   reserves. For each public row there is one comparison allowance per prior
   module. Grants also pay for locating their owner among the prior modules,
   up to 32 scope entries and four other visits. -/
namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 950000

def frameRows (f : Frame) (qs : List Row) := f.publicRows.length + qs.length
def publicCharge (owner p u g : Nat) := 1 + p + owner * p + u + (36 + owner) * g
def scopeCharge (owner edges : Nat) := 1 + owner + 1056 * edges
def frameTicks (owner : Nat) (f : Frame) (qs : List Row) :=
  publicCharge owner f.publicRows.length f.names.size f.sources.size + qs.length
def scopeTicks (owner : Nat) (p : Part) := scopeCharge owner p.deps.length

abbrev Payloads := List (List Row)

structure Batch where
  reg : Registry := {}
  rest : Payloads := []
  rows : Nat := 0
  ticks : Nat := 0

structure Good (b : Batch) : Prop where
  replay : b.reg.OK
  count : b.reg.net.size ≤ frameCap
  dense : b.reg.dict.size ≤ b.rows
  nodes : b.rows ≤ rowCap
  work : b.ticks ≤ workCap

def addFrame (i : Nat) (s : Scope) (b : Batch) (f : Frame) : Option Batch :=
  match b.rest with
  | [] => none
  | q::qs =>
    let rows := b.rows + frameRows f q
    let ticks := b.ticks + frameTicks i f q
    if b.reg.net.size < frameCap ∧ rows ≤ rowCap ∧ ticks ≤ workCap then
      (register b.reg i s.order f q).map fun r => ⟨r,qs,rows,ticks⟩
    else none

def appendedRows (xs : List Vertex) := (xs.map fun x => frameRows x.frame x.proof).sum
def appendedTicks (xs : List Vertex) := (xs.map fun x => frameTicks x.owner x.frame x.proof).sum

structure Appended (a b : Batch) (i : Nat) (s : Scope) (fs : List Frame)
    (xs : List Vertex) : Prop where
  net : b.reg.net.toList = a.reg.net.toList ++ xs
  frames : xs.map Vertex.frame = fs
  proofs : a.rest = xs.map Vertex.proof ++ b.rest
  scope : ∀ v ∈ xs, v.owner = i ∧ v.scope = s.order
  count : b.rows = a.rows + appendedRows xs
  work : b.ticks = a.ticks + appendedTicks xs

variable {a b c : Batch} {i : Nat} {s : Scope} {f : Frame} {fs : List Frame}
  {x : Vertex} {xs : List Vertex}

theorem addFrame_step (ok : Good a) (e : addFrame i s a f = some b) :
    Good b ∧ ∃ x, Appended a b i s [f] [x] := by
  unfold addFrame at e
  split at e
  · contradiction
  next q qs eq =>
    dsimp only at e
    split at e
    next room =>
      obtain ⟨r,h,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨good,_,x,net,rfl,own,scope,rfl,len⟩ := register_step ok.replay h
      have here : r.net[a.reg.net.size]? = some x := by rw [net,Array.getElem?_push_size]
      have size := (request_count (good.2 _ _ here).good.loaded).2
      have le : x.req.nodes.size ≤ frameRows x.frame x.proof := by
        rw [frameRows,← size]
        exact Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_right ..)) (Nat.le_add_right ..)
      refine ⟨⟨good,?_,Nat.le_trans len (Nat.add_le_add ok.dense le),room.2.1,room.2.2⟩,x,
        ?_,rfl,eq,?_,?_,?_⟩
      · change r.net.size ≤ _
        rw [net,Array.size_push]; exact room.1
      · change r.net.toList = _
        rw [net,Array.toList_push]
      · intro v p
        cases List.mem_singleton.mp p
        exact ⟨own,scope⟩
      · simp only [appendedRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      simp only [appendedTicks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,own]
    contradiction

theorem Appended.cons (first : Appended a b i s [f] [x]) (rest : Appended b c i s fs xs) :
    Appended a c i s (f::fs) (x::xs) := by
  have f1 := (List.cons.inj first.frames).1
  refine ⟨by rw [rest.net,first.net,List.append_assoc]; rfl,
    by rw [List.map_cons,rest.frames,f1],by rw [first.proofs,rest.proofs]; rfl,
    ?_,?_,?_⟩
  · intro y p
    rcases List.mem_cons.mp p with rfl|e
    · exact first.scope _ List.mem_cons_self
    exact rest.scope _ e
  · rw [rest.count,first.count,Nat.add_assoc]
    simp only [appendedRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [rest.work,first.work,Nat.add_assoc]
  simp only [appendedTicks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem addFrames_step (ok : Good a) (e : fs.foldlM (addFrame i s) a = some b) :
    Good b ∧ ∃ xs, Appended a b i s fs xs := by
  induction fs generalizing a with
  | nil =>
    cases e
    refine ⟨ok,[],by rw [List.append_nil],rfl,rfl,fun _ e => by contradiction,rfl,rfl⟩
  | cons f fs ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨u,h,v⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨t,x,p⟩ := addFrame_step ok h
    obtain ⟨g,xs,q⟩ := ih t v
    exact ⟨g,_,p.cons q⟩

end OathKernel.GraphCheck
