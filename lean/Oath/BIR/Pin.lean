import Oath.BIR.Readout
import Oath.BIR.ImmutableReadout
import Oath.BIR.Generic.Binding
import Oath.SHA256

/- Reproduce the pinned Oath hash from the independently decoded graph.
   Hashing is a file/identity check outside the soundness argument. That
   argument uses the actual declarations at the selected occurrences. -/
namespace Oath.BIR.Pin
open Public
set_option backward.match.sparseCases false

def hex (b : ByteArray) : String :=
  String.ofList (b.data.toList.flatMap fun x => [(x.toNat / 16).digitChar,(x.toNat % 16).digitChar])

private def uint (out : ByteArray) (i : Nat) : ByteArray := Id.run do
  let mut n := i
  let mut b := out
  for _ in List.range 5 do
    if n < 128 then return b.push n.toUInt8
    b := b.push (128 + (n % 128).toUInt8)
    n := n / 128
  return b

private def put (b : ByteArray) (s : String) := uint b s.utf8ByteSize ++ s.toUTF8

-- Global references use the referenced transparent identity in place
-- of the numerical address. Node order, unused nodes and duplicates
-- still matter. The addresses in this scan are already relocated.
private def digestTerms (prior : Array (Option ByteArray)) (nodes : Terms) : Option ByteArray := do
  let mut b := uint ByteArray.empty nodes.length
  for n in nodes do
    b := b.push n.ctorIdx.toUInt8
    match n with
    | .con c => b := b.push c.ctorIdx.toUInt8
    | .var i | .univ i => b := uint b i
    | .app i j | .pi i j | .lam i j => b := uint (uint b i) j
    | .glob i => b := b.push 0 ++ (← prior[i]?.join)
  return sha256 b

def identities (m : Module) (roles : Roles) : Option (List String) := do
  let u := hull m roles
  guard (accepts m u roles)
  let mut prior := #[]
  for d in m do
    if marked u prior.size then
      let a ← digestTerms prior d.statement
      let b ← digestTerms prior (← d.definition)
      prior := prior.push (some (sha256 ("oath.transparent.v1".toUTF8 ++ a ++ b)))
    else prior := prior.push none
  roles.mapM fun (i,_) => return hex (← prior[i]?.join)

def scalarHash (m : Module) : Option String := do
  let ids ← identities m scalarRoles
  let header := ["oath.claim.v1","frozen","oath-bir-v4","Nat; unsigned full range; signed nonnegative",
    "in-domain representability, normal return and value equality; admission"]
  let inputs := uint (header.foldl put ByteArray.empty) 1
  return hex (sha256 (("i64" :: "i64" :: ids).foldl put inputs))

private def putView (b : ByteArray) : Ty → Option ByteArray
  | .u32 => some (b.push 0)
  | .u64 => some (b.push 1)
  | .view none => some (b.push 2)
  | .view (some n) => if n < 2^32 then some (uint (b.push 3) n) else none
  | _ => none

def viewHash (m : Module) (c : Generic.Immutable.Spec) : Option String := do
  let ids ← identities m (viewRoles c)
  let header := ["oath.claim.slices.v2","oath-bir-v4",
    "707d5a09ca2173caae40573f6020cdf051a166c70c22ed5179bc1f64eb7f5c7a",
    "unsigned words; immutable represented lists with u64 length and exact static dimensions",
    "safety and upper bound on domain; equality under condition; admission of both"]
  let inputs ← c.params.foldlM putView (uint (header.foldl put ByteArray.empty) c.params.length)
  let result ← putView inputs c.result
  return hex (sha256 (ids.foldl put result))

def occurrence (g : Graph) (segment : Nat) (name : String) : Option Occurrence := do
  let m := (← Wire.itemAt g segment).spec
  let [(_,i)] := m.zipIdx.filter (fun (d,_) => decide (d.name = name)) | none
  return ⟨segment,i,name⟩

def selectView (g : Graph) (roles : List Occurrence) (params : List Ty) (result : Ty) :
    Option Generic.Immutable.Spec := do
  let slots := roles.map fun r => Graph.start g r.segment + r.localSlot
  let [d,l,c,f] := slots | none
  let m := Graph.statements g
  let pins ← slots.mapM fun i => return (i,← definitionAt m i)
  let spec : Generic.Immutable.Spec := ⟨params,result,d,l,c,f,pins⟩
  guard (viewReady g roles spec)
  return spec

private def wordName : Ty → String
  | .i64 => "i64"
  | .bool => "bool"
  | t => s!"u{t.width}"

-- A scalar counterexample specializes both public roles at one typed
-- point. The selected definitions may have several word arguments.
def pointHash (m : Module) (params : List Ty) (result : Ty) (domain function : Nat) :
    Option String := do
  let ids ← identities m [(domain,Generic.Immutable.quantify params B),
                          (function,Generic.Immutable.quantify params N)]
  let header := ["oath.claim.v1","frozen","oath-bir-v4","Nat; unsigned full range; signed nonnegative",
    "in-domain representability, normal return and value equality; admission"]
  let inputs := uint (header.foldl put ByteArray.empty) params.length
  return hex (sha256 ((params.map wordName ++ [wordName result] ++ ids).foldl put inputs))

private def hashImage (header : String) (wire : List Nat) :=
  hex (sha256 (header.toUTF8 ++ ByteArray.mk (wire.map Nat.toUInt8).toArray))

def referenceHash (c : Reference.Request) (wire : List Nat) :=
  let abi := s!"{wordName c.input}->{wordName c.result}"
  hashImage s!"oath.reference.v1\noath-bir-v4\n{abi}\n{c.interval.lo}:{c.interval.hi}\n" wire

open Generic

private def atomName : Entry.Atom → String
  | .unit => "unit"
  | .boolean => "bool"
  | .number t => (if t.signed then "i" else "u") ++ toString t.bits
  | .float n => s!"f{n}"

private def inputName (i : Entry.Input) : String :=
  let t := atomName i.atom
  match i.shape with
  | .value => "read " ++ t
  | .moved => "move " ++ t
  | .slice => s!"read [{t}]"
  | .array n => s!"read [{t};{n}]"
  | .vector _ => s!"inout Vec<{t}>"

def entryHash (s : Entry.Signature) (wire : List Nat) :=
  let args := String.intercalate "," (s.inputs.map inputName)
  hashImage s!"oath.entry.v1\noath-bir-v4\n{args}->{atomName s.result}\nzero\n" wire

-- A descriptor has a separate hash namespace. Its only checked conclusion
-- is the exact image and a typed zero coordinate for each parameter.
def entry (p : Entry.Pin) (hash : String) (wire : List Nat) :=
  p.check wire && decide (hash = entryHash p.signature wire)

theorem entry_bound {p : Entry.Pin} {hash : String} (ok : entry p hash wire = true) :
    hash = entryHash p.signature wire ∧ wire = p.wire ∧
    Entry.recover wire p.name = some p.signature ∧
    p.witness = List.replicate p.signature.inputs.length 0 := by
  obtain ⟨selected,key⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨same,_,zero,_,dec,read⟩ := Entry.Pin.bound selected
  exact ⟨of_decide_eq_true key,same,Option.bind_eq_some_iff.mpr ⟨_,dec,read⟩,zero⟩

def digest (m : Module) : Specification → Option String
  | .contract _ | .total _ | .counterexample (.contract ..) => some ""
  | .mathematical _ | .equiv _ | .counterexample (.mathematical ..) => scalarHash m
  | .immutable c _ | .swap c .. | .counterexample (.immutable c ..) => viewHash m c
  | .reference c ref | .counterexample (.reference c ref ..) => some (referenceHash c ref)

def verify (s : Specification) (request : Generic.Selection) (expected : String)
    (a : Application) (g : Graph) :=
  let m := Graph.statements g
  (digest m s).any fun actual => s.bind request expected actual a g m

theorem wrong_digest {s : Specification} (wrong : digest (Graph.statements g) s ≠ some expected) :
    verify s request expected a g = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,read,accept⟩ := (Option.any_eq_true ..).mp ok
  exact wrong (read.trans (congrArg some (Specification.bound accept).2.1.symm))

theorem verified {s : Specification} (checked : checkGraph fuel g = true)
    (ok : verify s request expected a g = true) :
    request = s.selection ∧ digest (Graph.statements g) s = some expected ∧ s.Adequate a := by
  obtain ⟨_,read,accept⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨intent,rfl,result⟩ := checked_specification checked accept
  exact ⟨intent,read,result⟩

end Oath.BIR.Pin
