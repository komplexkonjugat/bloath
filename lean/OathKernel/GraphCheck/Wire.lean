import OathKernel.GraphCheck.Graph

/- The consumer supplies G 03, the module count and the ordered modules.
   The separate proof stream contains just (row count, rows) per frame.
   All counts, dependencies and grant links are little-endian u16. The
   consumer chooses one provider interpretation η for the entire graph. -/
namespace OathKernel.GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

def byteCap := 8388608
abbrev Reader (α : Type) := Bytes → Option (α × Bytes)

def take16 : Reader Nat
  | a::b::bs => some (word a b,bs)
  | _ => none

def takeRow : Reader Row
  | o::a::b::c::d::e::f::g::h::i::j::k::l::bs => some (unpack o a b c d e f g h i j k l,bs)
  | _ => none

def repeatRead {α σ : Type} (get : σ → Option (α × σ)) : Nat → List α → σ → Option (List α × σ)
  | 0,rev,s => some (rev.reverse,s)
  | n+1,rev,s =>
    match get s with
    | none => none
    | some (a,rest) => repeatRead get n (a::rev) rest

def many {α σ : Type} (get : σ → Option (α × σ)) (count : Nat) := repeatRead get count []

def pinHeader : Reader Nat
  | 71::3::bs => do
    let (m,bs) ← take16 bs
    if m = 0 ∨ moduleCap < m then none else some (m,bs)
  | _ => none

def partHeader : Reader (Nat × Nat) := fun bs => do
  let (e,bs) ← take16 bs
  let (n,bs) ← take16 bs
  if moduleCap ≤ e ∨ n = 0 ∨ frameCap < n then none else some ((e,n),bs)

def frameHeader : Reader (Nat × Nat × Nat) := fun bs => do
  let (p,bs) ← take16 bs
  let (u,bs) ← take16 bs
  let (g,bs) ← take16 bs
  if u+g+1 ≠ p ∨ 64 < g then none else
    match bs with
    | 83::2::bs => some ((p,u,g),bs)
    | _ => none

/- The first pass examines counts and bitmap bits only. It never constructs
   a row, a dictionary entry, or a proof fact. Both streams must end exactly.
   Use bounded length traversal even on malformed, oversized lists. -/
def remaining : Nat → Bytes → Option Nat
  | n,[] => some n
  | 0,_::_ => none
  | n+1,_::bs => remaining n bs

structure Meter where
  pin : Bytes
  proof : Bytes
  frames : Nat := 0
  edges : Nat := 0
  rows : Nat := 0
  ticks : Nat := 0

def reserveFrames (budget owner : Nat) : Nat → Meter → Option Meter
  | 0,s => some s
  | n+1,s => do
    let ((p,u,g),bs) ← frameHeader s.pin
    let (q,ds) ← take16 s.proof
    let rows := s.rows + (p+q)
    let ticks := s.ticks + (publicCharge owner p u g + q)
    if cap < p+q ∨ rowCap < rows ∨ budget < ticks then none else
      let bs ← skipBytes (13*p) bs
      let bs ← skipMap u bs
      let bs ← skipBytes (2*g) bs
      let ds ← skipBytes (13*q) ds
      reserveFrames budget owner n {s with pin := bs,proof := ds,rows,ticks}

def reserveParts (budget : Nat) : Nat → Nat → Meter → Option Meter
  | 0,_,s => some s
  | m+1,i,s => do
    let ((e,n),bs) ← partHeader s.pin
    let frames := s.frames+n
    let edges := s.edges+e
    let ticks := s.ticks + scopeCharge i e
    if frameCap < frames ∨ edgeCap < edges ∨ budget < ticks then none else
      let bs ← skipBytes (2*e) bs
      let t ← reserveFrames budget i n {s with pin := bs,frames,edges,ticks}
      reserveParts budget m (i+1) t

def preflight (budget : Nat) (pin proof : Bytes) : Option Meter := do
  let room ← remaining byteCap pin
  let _ ← remaining room proof
  let (m,bs) ← pinHeader pin
  let s ← reserveParts budget m 0 {pin := bs,proof}
  if s.pin.isEmpty ∧ s.proof.isEmpty ∧ s.frames ≤ frameCap ∧ s.edges ≤ edgeCap ∧
      s.rows ≤ rowCap ∧ s.ticks ≤ budget then some s else none

-- Full decoding keeps the next free descriptor across module boundaries.
-- No byte of the proof stream participates in decoding the public plan.
abbrev Cursor := Nat × Bytes

def takeFrame (c : Cursor) : Option (Frame × Cursor) := do
  let ((p,u,g),bs) ← frameHeader c.2
  let (rs,bs) ← many takeRow p bs
  let ids ← readMap c.1 u bs
  let (links,bs) ← many take16 g ids.rest
  some (⟨rs,ids.ids,links.toArray⟩,ids.next,bs)

def takePart (c : Cursor) : Option (Part × Cursor) := do
  let ((e,n),bs) ← partHeader c.2
  let (deps,bs) ← many take16 e bs
  let (fs,t) ← many takeFrame n (c.1,bs)
  some (⟨deps,fs⟩,t)

structure Plan where
  parts : List Part

def layout (pin : Bytes) : Option Plan := do
  let (m,bs) ← pinHeader pin
  let (ps,t) ← many takePart m (0,bs)
  if t.2.isEmpty then some ⟨ps⟩ else none

def takePayload : Reader (List Row) := fun bs => do
  let (q,bs) ← take16 bs
  many takeRow q bs

def payloads (p : Plan) (proof : Bytes) : Option Payloads := do
  let (qs,bs) ← many takePayload (flatten p.parts).length proof
  if bs.isEmpty then some qs else none

structure Evidence where
  -- References to the two original inputs, with no serialization into one another.
  inputs : Bytes × Bytes
  plan : Plan
  proofs : Payloads
  state : State
  last : Vertex

def Evidence.reg (e : Evidence) := e.state.batch.reg
def Evidence.root (e : Evidence) := e.reg.net.size - 1
def Evidence.residual (e : Evidence) := support e.reg.net e.root

def checkGraph (budget : Nat) (consumerPin detachedPayloads : Bytes) : Option Evidence := do
  if budget = 0 ∨ workCap < budget then none else
    let bill ← preflight budget consumerPin detachedPayloads
    let p ← layout consumerPin
    let qs ← payloads p detachedPayloads
    if bill.ticks ≠ price p.parts qs then none else
      let s ← checkPlan budget p.parts qs
      let x ← s.batch.reg.net[s.batch.reg.net.size-1]?
      some ⟨(consumerPin,detachedPayloads),p,qs,s,x⟩

def verdict (budget : Nat) (pin proof : Bytes) :=
  (checkGraph budget pin proof).map Evidence.residual

structure Decoded (budget : Nat) (pin proof : Bytes) (e : Evidence) : Prop where
  exactInputs : e.inputs = (pin,proof)
  lengths : pin.length + proof.length ≤ byteCap
  reserved : ∃ s, preflight budget pin proof = some s ∧ s.ticks = price e.plan.parts e.proofs ∧
    s.frames ≤ frameCap ∧ s.edges ≤ edgeCap ∧ s.rows ≤ rowCap ∧ s.ticks ≤ budget
  publicPlan : layout pin = some e.plan
  proofRows : payloads e.plan proof = some e.proofs
  accepted : checkPlan budget e.plan.parts e.proofs = some e.state
  last : e.reg.net[e.root]? = some e.last

variable {pin proof other ds : Bytes} {budget more : Nat} {e f : Evidence}

theorem zero_refused (pin proof : Bytes) : checkGraph 0 pin proof = none := rfl

theorem remaining_ok {n left : Nat} (h : remaining n pin = some left) :
    pin.length + left = n := by
  induction pin generalizing n with
  | nil => rw [remaining] at h; cases h; exact Nat.zero_add _
  | cons a bs ih =>
    cases n with
    | zero => contradiction
    | succ n => rw [List.length_cons,Nat.succ_add,ih (n := n) h]

theorem preflight_ok {s : Meter} (h : preflight budget pin proof = some s) :
    pin.length + proof.length ≤ byteCap ∧ s.frames ≤ frameCap ∧ s.edges ≤ edgeCap ∧
    s.rows ≤ rowCap ∧ s.ticks ≤ budget := by
  unfold preflight at h
  obtain ⟨room,a,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨left,b,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨m,bs⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next room =>
    cases h
    refine ⟨?_,room.2.2⟩
    rw [← remaining_ok a,← remaining_ok b]
    exact Nat.add_le_add_left (Nat.le_add_right ..) _
  contradiction

theorem graph_decode (h : checkGraph budget pin proof = some e) : Decoded budget pin proof e := by
  unfold checkGraph at h
  split at h
  · contradiction
  obtain ⟨s,a,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,b,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨qs,c,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · contradiction
  rename_i same
  obtain ⟨v,d,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,pos,last⟩ := Option.bind_eq_some_iff.mp h
  cases last
  have room := preflight_ok a
  exact ⟨rfl,room.1,⟨s,a,Decidable.of_not_not same,room.2⟩,b,c,d,pos⟩

-- One pin determines one public plan, even when proofs differ. A detached
-- proof alone need not uniquely identify the consumer's statement.
theorem pin_plan (p : checkGraph budget pin proof = some e)
    (q : checkGraph more pin ds = some f) : e.plan = f.plan :=
  Option.some.inj ((graph_decode p).publicPlan.symm.trans (graph_decode q).publicPlan)

theorem literal_binding (p : checkGraph budget pin proof = some e)
    (q : checkGraph more other ds = some f) : e = f ↔ pin = other ∧ proof = ds := by
  constructor
  · rintro rfl
    exact Prod.mk.inj ((graph_decode p).exactInputs.symm.trans (graph_decode q).exactInputs)
  rintro ⟨rfl,rfl⟩
  have plan := pin_plan p q
  have a := graph_decode p
  have b := graph_decode q
  have rows := a.proofRows
  rw [plan,b.proofRows,Option.some.injEq] at rows
  have state := checkPlan_run a.accepted
  rw [plan,← rows,checkPlan_run b.accepted,Option.some.injEq] at state
  have last := a.last
  unfold Evidence.root Evidence.reg at last
  rw [← state] at last
  have endEq := Option.some.inj (last.symm.trans b.last)
  have inputs := a.exactInputs.trans b.exactInputs.symm
  cases e; cases f
  cases inputs; cases plan; cases rows; cases state; cases endEq
  rfl

theorem graph_sound (h : checkGraph budget pin proof = some e) :
    Decoded budget pin proof e ∧ Verified budget e.plan.parts e.proofs e.state ∧
    e.state.batch.ticks ≤ budget ∧ budget ≤ workCap ∧
    e.residual.Nodup ∧ (∀ a, a ∈ e.residual ↔ Exposed e.reg.net e.root a) ∧
    (∀ η, Holds e.reg e.root η → Claim e.last.frame.publicRows η) := by
  have d := graph_decode h
  have s := checkPlan_sound d.accepted
  have ok : e.reg.OK := s.valid.good.replay
  have lt := (Array.getElem?_eq_some_iff.mp d.last).1
  exact ⟨d,s,s.cost.1,s.cost.2,(support_paths ok lt).1,fun _ => support_exact ok lt,
    fun _ held => root_claim ok d.last ((realized_iff ok lt).mpr held)⟩

theorem graph_closed (h : checkGraph budget pin proof = some e) (closed : e.residual = []) :
    ∀ η, Claim e.last.frame.publicRows η := by
  have d := graph_decode h
  exact root_closed (checkPlan_sound d.accepted).valid.good.replay d.last closed

end OathKernel.GraphCheck
