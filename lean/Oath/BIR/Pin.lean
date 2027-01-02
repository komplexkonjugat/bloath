import Oath.BIR.Generic.Entry
import Oath.BIR.Generic.Reference
import Oath.SHA256

/- The consumer computes the oath hash from its selected image and ABI. -/
namespace Oath.BIR.Pin
set_option backward.match.sparseCases false

def hex (b : ByteArray) : String :=
  String.ofList (b.data.toList.flatMap fun x => [(x.toNat / 16).digitChar,(x.toNat % 16).digitChar])

private def wordName : Ty → String
  | .i64 => "i64"
  | .bool => "bool"
  | t => s!"u{t.width}"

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

end Oath.BIR.Pin
