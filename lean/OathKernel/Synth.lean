import OathKernel.Boundary

/- A closed residual has two representations. Selectors leave the
   computation to the proof graph checker; a column compares the ordered results of a
   consumer reduction. Both bind the complete pre-interning request. -/
namespace OathKernel.Synth
open GraphCheck
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

structure Cell where
  project : Bool
  right : Bool
  x : Nat
  y : Nat
  want : Nat

def Cell.pick (c : Cell) := if c.right then c.y else c.x
def Cell.valid (c : Cell) := c.pick = c.want
def Cell.bytes (c : Cell) : Bytes :=
  UInt8.ofNat (2*c.project.toNat + c.right.toNat) :: [c.x,c.y,c.want].flatMap (Cert.le 2)

inductive Plan where
  | test (c : Cell)
  | both (l r : Plan)

abbrev Pairs := List (Nat × Nat)

def Plan.pairs : Plan → Pairs
  | .test c => [(c.pick,c.want)]
  | .both l r => l.pairs ++ r.pairs

def Plan.valid : Plan → Prop
  | .test c => c.valid
  | .both l r => l.valid ∧ r.valid

def Plan.bytes : Plan → Bytes
  | .test c => c.bytes
  | .both l r => l.bytes ++ r.bytes ++ [4]

def Plan.fits (v : Nat) : Plan → Bool
  | .test c => decide (c.x < v+2 ∧ c.y < v+2 ∧ c.want < v+2)
  | .both l r => l.fits v && r.fits v

def Equal (ps : Pairs) := ∀ p ∈ ps, p.1 = p.2

theorem flatten (t : Plan) : Equal t.pairs ↔ t.valid := by
  induction t with
  | test c =>
    exact ⟨fun h => h _ List.mem_cons_self,fun h p mem => by
      cases List.mem_singleton.mp mem; exact h⟩
  | both a b l r =>
    rw [Plan.pairs,Plan.valid,← l,← r]
    exact ⟨fun h => ⟨fun _ m => h _ (List.mem_append_left _ m),
      fun _ m => h _ (List.mem_append_right _ m)⟩,
      fun h p mem => (List.mem_append.mp mem).elim (h.1 p) (h.2 p)⟩

inductive Goal where
  | selectors (vars : Nat) (plan : Plan)
  | column (ordered : Bool) (pairs : Pairs)

def Goal.valid : Goal → Prop
  | .selectors _ t => t.valid
  | .column _ ps => Equal ps

def Goal.bytes : Goal → Bytes
  | .selectors v t => [0] ++ Cert.le 2 v ++ t.bytes
  | .column ordered ps => (if ordered then 2 else 1) ::
      ps.flatMap (fun p => Cert.le 8 p.1 ++ Cert.le 8 p.2)

def intern {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::xs =>
    let tail := intern xs
    if tail.any (fun b => decide (a = b)) then tail else a::tail

theorem retained {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ intern xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons a xs ih =>
    rw [intern,List.mem_cons,← ih]
    dsimp only
    split
    next h =>
      obtain ⟨b,mem,eq⟩ := List.any_eq_true.mp h
      have found : a ∈ intern xs := (of_decide_eq_true eq).symm ▸ mem
      exact ⟨Or.inr,fun z => z.elim (fun e => e.symm ▸ found) id⟩
    exact List.mem_cons

def keep (ordered : Bool) (ps : Pairs) := if ordered then ps else intern ps
def names (ps : Pairs) := intern (ps.map Prod.fst ++ ps.map Prod.snd)

def rank (n : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => if n = x then 0 else rank n xs + 1

def address : Nat → Nat
  | 0 => 0
  | n+1 => n+2

def labels (ps : Pairs) (side : Nat × Nat → Nat) :=
  ps.map fun p => address (rank (side p) (names ps))

theorem lookup_rank {n : Nat} {xs : List Nat} (h : n ∈ xs) :
    position xs (rank n xs) = some n := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [rank]
    split
    next e => rw [e]; rfl
    next ne => exact ih ((List.mem_cons.mp h).resolve_left ne)

theorem reflect_columns {ordered : Bool} {ps : Pairs}
    (same : labels (keep ordered ps) Prod.fst = labels (keep ordered ps) Prod.snd) :
    Equal ps := by
  intro p h
  let xs := keep ordered ps
  have mem : p ∈ xs := by
    unfold xs keep
    split
    · exact h
    exact retained.mpr h
  have eq := List.map_inj_left.mp same p mem
  have inject (i j : Nat) (e : address i = address j) : i = j := by
    cases i <;> cases j <;> simp only [address,Nat.succ.injEq] at e <;> first | contradiction | exact e | rfl | exact congrArg Nat.succ e
  have l : p.1 ∈ names xs := retained.mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩))
  have r : p.2 ∈ names xs := retained.mpr
    (List.mem_append_right _ (List.mem_map.mpr ⟨p,mem,rfl⟩))
  have k := inject _ _ eq
  exact Option.some.inj ((lookup_rank l).symm.trans
    ((congrArg (position (names xs)) k).trans (lookup_rank r)))

-- Generate the statement and derivation in postorder. The previous
-- fresh pair is available for an adjacent second projection only.
structure Output where
  nodes : Array Row
  facts : Array Row := #[]
  top : Nat
  previous : Option (Nat × Nat) := none

def leaf (c : Cell) (s : Output) : Output :=
  let i := s.nodes.size
  let reuse := s.previous == some (c.x,c.y)
  let fresh := c.project && !reuse
  let nodes := if fresh then s.nodes.push {op:=2,a:=c.x,b:=c.y} else s.nodes
  let op : Row := if c.project then
    {op:=if c.right then 4 else 3,a:=if reuse then i-3 else i}
    else {op:=5,a:=c.right.toNat,b:=c.x,c:=c.y}
  { s with
    nodes := (nodes.push op).push {op:=9,a:=nodes.size,b:=c.want}
    facts := s.facts.push {op:=38,a:=s.top,b:=nodes.size+1}
    previous := if fresh then some (c.x,c.y) else none }

def lower : Plan → Output → Output
  | .test c,s => leaf c s
  | .both l r,s =>
    let a := lower l s
    let b := lower r a
    { b with
      nodes := b.nodes.push {op:=10,a:=a.nodes.size-1,b:=b.nodes.size-1}
      facts := b.facts.push {op:=65,a:=s.top,b:=b.nodes.size,c:=a.facts.size-1,d:=b.facts.size-1}
      previous := none }

def spine (ports : List Nat) (initial : Array Row) : Array Row × Nat :=
  match ports.reverse with
  | [] => (initial,0)
  | x::xs => xs.foldl (fun (p : Array Row × Nat) y =>
      (p.1.push {op:=2,a:=y,b:=p.2},p.1.size)) (initial,x)

def variables (v : Nat) : List Row := (List.range v).map fun i => {op:=1,a:=i}

def synth : Goal → Option Output
  | .selectors v t =>
    if v ≤ 64 ∧ t.fits v then
      let base := (([{op:=0},{op:=2}] : List Row) ++ variables v ++ [({op:=7} : Row)]).toArray
      let s := lower t {nodes:=base,top:=v+2}
      if s.nodes.size + s.facts.size + 2 ≤ 65535 then some s else none
    else none
  | .column ordered pairs =>
    if pairs = [] ∨ rowCap < pairs.length ∨
        ¬pairs.all (fun p => decide (p.1 < 2^64 ∧ p.2 < 2^64)) then none else
    let ps := keep ordered pairs
    let v := (names ps).length-1
    if v > 64 ∨ 6+v+2*ps.length > 65535 then none else
    let l := labels ps Prod.fst
    let r := labels ps Prod.snd
    let left := spine l (([{op:=0},{op:=7}] : List Row) ++ variables v).toArray
    let (b,right) := if l = r then left else spine r left.1
    some {nodes:=b.push {op:=9,a:=left.2,b:=right},top:=1,facts:=#[{op:=36,a:=1,b:=b.size}]}

structure Proposal where
  job : JobAdapter.ByteJob
  proof : Bytes

def emitProofGraph (s : Subject) (goal : Goal) : Option Proposal := do
  let out ← synth goal
  let root := (out.nodes.push {op:=17,a:=out.top,b:=out.nodes.size-1}).toList
  let proof := (out.facts.push {op:=31,a:=out.facts.size-1}).toList
  let expected := {s with linked := s.linked ++ [goal.bytes]}
  return ⟨⟨expected,Job.singlePin root,body root⟩,Job.singleProof proof⟩

def packD (budget : Nat) (s : Subject) (goal : Goal) : Option Bytes := do
  let p ← emitProofGraph s goal
  Cert.encode_cert p.job p.job.expected budget p.proof []

end OathKernel.Synth
