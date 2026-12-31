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

def remaining (o : Object) (v : View) (cursor look used : Nat) : Option View :=
  if ready o v ∧ window v.len cursor look ∧ used ≤ look then
    some {v with start := v.start+cursor+used, len := look-used}
  else none

theorem advance {o : Object} {v : View} {i n k : Nat} (live : ready o v)
    (room : window v.len i n) (take : k ≤ n) :
    ∃ tail, remaining o v i n k = some tail ∧ ready o tail ∧ tail.len = n-k ∧
      i+k ≤ v.len ∧ tail.len ≤ v.len-(i+k) ∧
      (0 < k → v.len-(i+k) < v.len-i) ∧
      ∀ j, j < tail.len → read o tail j = read o v (i+k+j) := by
  have limit := (window_iff ..).mp room
  have atEnd : i+k+(n-k) ≤ v.len := by
    rw [Nat.add_assoc,Nat.add_sub_of_le take]
    exact limit
  have atStart := Nat.le_trans (Nat.le_add_right ..) atEnd
  let t := {v with start := v.start+i+k, len := n-k}
  have valid : ready o t := by
    obtain ⟨prior,extent⟩ := Bool.and_eq_true_iff.mp live
    refine Bool.and_eq_true_iff.mpr ⟨prior,(window_iff ..).mpr ?_⟩
    change v.start+i+k+(n-k) ≤ o.bytes.length
    rw [Nat.add_assoc v.start i k,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left atEnd v.start) ((window_iff ..).mp extent)
  refine ⟨t,ite_eq_left ⟨live,room,take⟩,valid,rfl,atStart,?_,?_,?_⟩
  · exact Nat.le_sub_of_add_le ((Nat.add_comm (i+k) (n-k)) ▸ atEnd)
  · intro step
    have forward := Nat.lt_add_of_pos_right (n:=i) step
    exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le forward atStart) forward
  intro j hj
  have safe := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (i+k)) atEnd
  rw [read,read,ite_eq_left ⟨valid,hj⟩,ite_eq_left ⟨live,safe⟩]
  change position o.bytes (v.start+i+k+j) = _
  rw [Nat.add_assoc v.start i k,Nat.add_assoc]

inductive Endian where | little | big

def word16 (order : Endian) (a b : UInt8) : Nat :=
  match order with
  | .little => a.toNat + 256*b.toNat
  | .big => b.toNat + 256*a.toNat

def loadPair (o : Object) (v : View) (i : Nat) (order : Endian) (alignment := 1) :
    Option Nat := do
  if alignment = 1 then
    let pair ← remaining o v i 2 0
    return word16 order (← read o pair 0) (← read o pair 1)
  else none

theorem load_pair {o : Object} {v : View} {i : Nat} (ok : ready o v) (inRange : window v.len i 2) :
    ∃ a b, read o v i = some a ∧ read o v (i+1) = some b ∧
      ∀ order, loadPair o v i order = some (word16 order a b) := by
  obtain ⟨a,l,_⟩ := stable ok (inside inRange (by decide : 0 < 2))
  obtain ⟨b,r,_⟩ := stable ok (inside inRange (by decide : 1 < 2))
  obtain ⟨pair,span,_,len,_,_,_,same⟩ := advance ok inRange (Nat.zero_le _)
  have lo : read o pair 0 = some a := (same 0 (by rw [len]; decide)).trans l
  have hi : read o pair 1 = some b := (same 1 (by rw [len]; decide)).trans r
  refine ⟨a,b,l,r,fun order => ?_⟩
  rw [loadPair,ite_eq_left rfl]
  exact Option.bind_eq_some_iff.mpr ⟨pair,span,Option.bind_eq_some_iff.mpr
    ⟨a,lo,Option.bind_eq_some_iff.mpr ⟨b,hi,rfl⟩⟩⟩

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
  deriving DecidableEq

def Ty.tag : Ty → UInt8
  | .bool => 0 | .u8 => 1 | .u64 => 2 | .bytes => 3 | .str => 4
  | .report => 5 | .optionByte => 6 | .optionWord => 7 | .u16 => 8 | .u32 => 9

structure Schema where
  inputs : List Ty
  result : Ty
  mayFail : Bool := false

structure Report where
  domain : String
  resolver : String
  ok : Bool
  problems : Nat
  warnings : Nat
  errors : Nat
  spf : Bytes
  dmarc : Bytes
  dkim : List Bytes

def Report.atCount (r : Report) : Nat → Option Nat
  | 3 => some r.problems
  | 4 => some r.warnings
  | 5 => some r.errors
  | _ => none

inductive Argument where
  | bool (x : Bool)
  | u8 (x : UInt8)
  | u16 (x : UInt16)
  | u32 (x : UInt32)
  | u64 (x : UInt64)
  | bytes (o : Object) (v : View)
  | str (x : String)
  | report (x : Report)
  | optionByte (x : Option UInt8)
  | optionWord (x : Option UInt64)

def Argument.ty : Argument → Ty
  | .bool _ => .bool | .u8 _ => .u8 | .u16 _ => .u16 | .u32 _ => .u32 | .u64 _ => .u64
  | .bytes .. => .bytes | .str _ => .str | .report _ => .report
  | .optionByte _ => .optionByte | .optionWord _ => .optionWord

def Argument.valid : Argument → Bool
  | .bytes o v => ready o v && [v.origin,v.generation,v.ticket,v.start,v.len,v.stride,o.bytes.length].all
      (fun i => decide (i < 2^64))
  | .report r => decide (r.problems < 2^64 ∧ r.warnings < 2^64 ∧ r.errors < 2^64)
  | _ => true

def text (s : String) := Cert.blob s.toUTF8.data.toList

def Argument.encode : Argument → Bytes
  | .bool b => [UInt8.ofNat b.toNat]
  | .u8 x => [x]
  | .u16 x => Cert.le 2 x.toNat
  | .u32 x => Cert.le 4 x.toNat
  | .u64 x => Cert.le 8 x.toNat
  | .bytes o v => [v.origin,v.generation,v.ticket,v.start,v.len,v.stride].flatMap (Cert.le 8) ++
      Cert.blob o.bytes
  | .str s => text s
  | .optionByte x => tagged x
  | .optionWord none => [0]
  | .optionWord (some x) => 1::Cert.le 8 x.toNat
  | .report r =>
    text r.domain ++ text r.resolver ++ [UInt8.ofNat r.ok.toNat] ++
    [r.problems,r.warnings,r.errors].flatMap (Cert.le 8) ++ Cert.blob r.spf ++ Cert.blob r.dmarc ++
    Cert.le 8 r.dkim.length ++ r.dkim.flatMap Cert.blob

def capture (s : Schema) (args : List Argument) : Option Bytes :=
  if args.map Argument.ty = s.inputs ∧ args.length ≤ 255 ∧ args.all Argument.valid then
    let data := args.flatMap Argument.encode
    if data.length ≤ GraphCheck.byteCap then some data else none
  else none

theorem captured {s : Schema} {args : List Argument} {w : Bytes} (h : capture s args = some w) :
    args.map Argument.ty = s.inputs ∧ (∀ a ∈ args, a.valid) ∧ w = args.flatMap Argument.encode := by
  unfold capture at h
  split at h
  next ok =>
    dsimp only at h
    split at h
    · exact ⟨ok.1,List.all_eq_true.mp ok.2.2,(Option.some.inj h).symm⟩
    contradiction
  contradiction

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

def bind (s : Schema) (name ref impl : Bytes) (args : List Argument) (x y : Committed) : Option Subject := do
  if x = y ∧ s.inputs.length ≤ 255 ∧ name ≠ [] ∧ ref ≠ [] ∧ impl ≠ [] then
    let witness ← capture s args
    let b ← observe s x.exit
    let domain := [66,68,82,89,1,UInt8.ofNat s.inputs.length] ++ s.inputs.map Ty.tag
    return ⟨.sourceFragment,name,[witness,b,x.state,x.rights,x.events],ref,[],impl,impl,
      domain,[s.result.tag,if s.mayFail then 1 else 0],[]⟩
  else none

theorem committed {s : Schema} {n a b : Bytes} {args : List Argument} {x y : Committed} {j : Subject}
    (h : bind s n a b args x y = some j) :
    x = y ∧ j.original = a ∧ j.candidate = b ∧ j.released = b ∧
    ∃ w v, capture s args = some w ∧ observe s x.exit = some v ∧
      j.linked = [w,v,x.state,x.rights,x.events] := by
  unfold bind at h
  split at h
  next ok =>
    obtain ⟨w,save,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,read,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨ok.1,rfl,rfl,rfl,w,v,save,read,rfl⟩
  contradiction

end OathKernel.Boundary
