import OathKernel.Cert

namespace OathKernel.Boundary
set_option backward.match.sparseCases false

def window (n i k : Nat) := decide (i ≤ n) && decide (k ≤ n-i)

theorem window_iff (n i k : Nat) : window n i k = true ↔ i+k ≤ n := by
  rw [window,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,Nat.add_comm i k]
  exact ⟨fun h => Nat.add_le_of_le_sub h.1 h.2,
    fun h => ⟨Nat.le_trans (Nat.le_add_left ..) h,Nat.le_sub_of_add_le h⟩⟩

theorem inside {n i k j : Nat} (ok : window n i k) (p : j < k) : i+j < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left p i) ((window_iff ..).mp ok)

structure Object where
  id : Nat
  generation : Nat
  ticket : Nat
  live : Bool
  bytes : Bytes

structure View where
  origin : Nat
  generation : Nat
  ticket : Nat
  start : Nat
  len : Nat
  stride : Nat := 1

def ready (o : Object) (v : View) : Bool :=
  o.live && decide (v.ticket ≠ 0 ∧ v.ticket = o.ticket ∧ v.origin = o.id ∧
    v.generation = o.generation ∧ v.stride = 1) && window o.bytes.length v.start v.len

def read (o : Object) (v : View) (i : Nat) : Option UInt8 :=
  if ready o v ∧ i < v.len then position o.bytes (v.start+i) else none

theorem stable {o : Object} {v : View} {i : Nat} (ok : ready o v) (p : i < v.len) :
    ∃ b, read o v i = some b ∧ position o.bytes (v.start+i) = some b := by
  obtain ⟨b,h⟩ := position_some (inside (Bool.and_eq_true_iff.mp ok).2 p)
  exact ⟨b,(ite_eq_left (And.intro ok p)).trans h,h⟩

theorem no_access {o : Object} {v : View} {i : Nat}
    (h : ready o v = false ∨ v.len ≤ i) : read o v i = none := by
  unfold read
  apply ite_eq_right
  rintro ⟨a,b⟩
  exact h.elim (fun f => Bool.false_ne_true (f.symm.trans a)) (Nat.not_le_of_lt b)

inductive Endian where | little | big

def word16 (order : Endian) (a b : UInt8) : Nat :=
  match order with
  | .little => a.toNat + 256*b.toNat
  | .big => b.toNat + 256*a.toNat

def loadPair (o : Object) (v : View) (i : Nat) (order : Endian) (alignment := 1) :
    Option Nat := do
  if alignment = 1 ∧ window v.len i 2 then
    return word16 order (← read o v i) (← read o v (i+1))
  else none

theorem load_pair {o : Object} {v : View} {i : Nat} (ok : ready o v) (inRange : window v.len i 2) :
    ∃ a b, read o v i = some a ∧ read o v (i+1) = some b ∧
      ∀ order, loadPair o v i order = some (word16 order a b) := by
  obtain ⟨a,l,_⟩ := stable ok (inside inRange (by decide : 0 < 2))
  obtain ⟨b,r,_⟩ := stable ok (inside inRange (by decide : 1 < 2))
  refine ⟨a,b,l,r,fun order => ?_⟩
  change read o v i = some a at l
  rw [loadPair,ite_eq_left ⟨rfl,inRange⟩,l,r]
  rfl

def optionByte : Bytes → Option (Option UInt8)
  | [0] => some none
  | [1,b] => some (some b)
  | _ => none

def tagged : Option UInt8 → Bytes
  | none => [0]
  | some b => [1,b]

theorem option_exact (x : Option UInt8) : optionByte (tagged x) = some x := by cases x <;> rfl

theorem no_inactive (b : UInt8) : optionByte [0,b] = none ∧ (optionByte [0]).join = none :=
  ⟨rfl,rfl⟩

-- A common, unmodified base carries the untouched coordinates, including
-- nominal nested values. Only the changed fields need equality facts.
def overlay {F : Nat → Type} (base edits : ∀ i, F i) (keys : List Nat) (i : Nat) :=
  if keys.any (fun k => decide (i = k)) then edits i else base i

def frameFacts (keys : List Nat) : List (Option Nat) := none :: keys.map some

theorem sparse {F : Nat → Type} (base x y : ∀ i, F i) (keys : List Nat)
    (agree : ∀ i ∈ keys, x i = y i) :
    overlay base x keys = overlay base y keys ∧
    (∀ i, i ∉ keys → overlay base x keys i = base i) ∧
    (frameFacts keys).length = keys.length + 1 := by
  refine ⟨funext fun i => ?_,fun i h => ite_eq_right ?_,?_⟩
  · unfold overlay
    split
    next h =>
      obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp h
      exact agree i ((of_decide_eq_true eq).symm ▸ mem)
    rfl
  · intro test
    obtain ⟨k,mem,eq⟩ := List.any_eq_true.mp test
    exact h ((of_decide_eq_true eq).symm ▸ mem)
  · rw [frameFacts,List.length_cons,List.length_map]

structure FieldPort where
  field : Nat
  lhs : Nat
  rhs : Nat
  fact : Nat

def frameNodes (base nodes : Nat) (ports : List FieldPort) : List Row :=
  {op:=9,a:=base,b:=base} :: ports.reverse.zipIdx.flatMap fun (p,i) =>
    let n := nodes+1+3*i
    [{op:=2,a:=p.lhs,b:=if i = 0 then base else n-3},
     {op:=2,a:=p.rhs,b:=if i = 0 then base else n-2},
     {op:=9,a:=n,b:=n+1}]

def frameProof (domain nodes facts : Nat) (ports : List FieldPort) : List Row :=
  {op:=36,a:=domain,b:=nodes} :: ports.reverse.zipIdx.map fun (p,i) =>
    {op:=71,a:=domain,b:=nodes+3*(i+1),c:=p.fact,d:=facts+i}

def product (base : Tree) (value : Nat → Tree) (address : FieldPort → Nat) :
    List FieldPort → Tree
  | [] => base
  | p::ps => .fork (value (address p)) (product base value address ps)

-- This counts the added proof suffix only. Each referenced field equality
-- must have been derived in the prefix, under the same antecedent.
theorem frame_cost (domain base nodes facts : Nat) (ports : List FieldPort)
    (value : Nat → Tree) (proved : ∀ p ∈ ports, value p.lhs = value p.rhs) :
    product (value base) value FieldPort.lhs ports = product (value base) value FieldPort.rhs ports ∧
    (frameProof domain nodes facts ports).length = ports.length + 1 ∧
    (frameNodes base nodes ports).length = 3*ports.length + 1 := by
  refine ⟨?_,?_,?_⟩
  · induction ports with
    | nil => rfl
    | cons p ps ih =>
      rw [product,product,proved p List.mem_cons_self,ih (fun _ m => proved _ (List.mem_cons_of_mem _ m))]
  · rw [frameProof,List.length_cons,List.length_map,List.length_zipIdx,List.length_reverse]
  · have triples {α : Type} (f : α → List Row) (three : ∀ a, (f a).length = 3) (xs : List α) :
        (xs.flatMap f).length = 3*xs.length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatMap_cons,List.length_append,three,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rw [frameNodes,List.length_cons,triples _ (by intro; rfl),List.length_zipIdx,List.length_reverse]

inductive Ty where
  | bool | u8 | u64 | bytes | str | report | optionByte | optionWord | u16 | u32

def Ty.tag : Ty → UInt8
  | .bool => 0 | .u8 => 1 | .u64 => 2 | .bytes => 3 | .str => 4
  | .report => 5 | .optionByte => 6 | .optionWord => 7 | .u16 => 8 | .u32 => 9

structure Schema where
  inputs : List Ty
  result : Ty
  mayFail : Bool := false

inductive Exit where
  | normal (bytes : Bytes)
  | fail (error : Bytes)
  | trap (kind : UInt8) (site : Nat)
  deriving DecidableEq

structure Committed where
  exit : Exit
  state : Bytes := []
  rights : Bytes := []
  events : Bytes := []
  deriving DecidableEq

def resultOK : Ty → Bytes → Bool
  | .bool,b => decide (b = [0] ∨ b = [1])
  | .u8,b => decide (b.length = 1)
  | .u16,b => decide (b.length = 2)
  | .u32,b => decide (b.length = 4)
  | .u64,b => decide (b.length = 8)
  | .optionByte,b => (optionByte b).isSome
  | .optionWord,b => decide (b = [0] ∨ b.head? = some 1 ∧ b.length = 9)
  | _,_ => false

def observe (s : Schema) : Exit → Option Bytes
  | .normal b => if resultOK s.result b then some (0::b) else none
  | .fail b => if s.mayFail then some (1::b) else none
  | .trap .. => none

def bind (s : Schema) (name ref impl witness : Bytes) (x y : Committed) : Option Subject := do
  if x = y ∧ s.inputs.length ≤ 255 ∧ name ≠ [] ∧ ref ≠ [] ∧ impl ≠ [] then
    let b ← observe s x.exit
    let domain := [66,68,82,89,1,UInt8.ofNat s.inputs.length] ++ s.inputs.map Ty.tag
    return ⟨.sourceFragment,name,[witness,b,x.state,x.rights,x.events],ref,[],impl,impl,
      domain,[s.result.tag,if s.mayFail then 1 else 0],[]⟩
  else none

theorem committed {s : Schema} {n a b w : Bytes} {x y : Committed} {j : Subject}
    (h : bind s n a b w x y = some j) :
    x = y ∧ j.original = a ∧ j.candidate = b ∧ j.released = b ∧
    ∃ v, observe s x.exit = some v ∧ j.linked = [w,v,x.state,x.rights,x.events] := by
  unfold bind at h
  split at h
  next ok =>
    obtain ⟨v,read,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨ok.1,rfl,rfl,rfl,v,read,rfl⟩
  contradiction

end OathKernel.Boundary
