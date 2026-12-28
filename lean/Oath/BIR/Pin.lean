import Oath.BIR.Rewrite
import Oath.BIR.ImmutableReadout
import Oath.SHA256

/- Reproduce the pinned Oath hash from the independently decoded graph.
   Hashing is a file/identity check outside the soundness argument. That
   argument uses the actual declarations at the selected occurrences. -/
namespace Oath.BIR.Pin
open Public

def hex (b : ByteArray) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList (b.data.toList.flatMap fun x => [digits[x.toNat / 16]!,digits[x.toNat % 16]!])

private def uint (out : ByteArray) (i : Nat) : ByteArray := Id.run do
  let mut n := i
  let mut b := out
  for _ in [:5] do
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
  let m := (← g[segment]?).spec
  let [(_,i)] := m.zipIdx.filter (fun (d,_) => d.name == name) | none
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

end Oath.BIR.Pin
