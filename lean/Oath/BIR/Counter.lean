import Oath.BIR.Generic.Observation
import Oath.BIR.Claims
import Oath.BIR.ImmutableRoots
import Oath.BIR.Validate

/- Independent OCV1, OCV2 and OCV3 adapters. Reading the envelope gives
   untrusted data. The consumer supplies the point, source binding, entry,
   platform, linked image and (when applicable) the mathematical specification
   or original reference. No file named by the producer is opened here. -/
namespace Oath.BIR.Generic.OCV
open Immutable
set_option backward.match.sparseCases false

inductive Format where
  | contract
  | scalar (params : List Ty) (result : Ty)
  | views (result : Ty)
  deriving DecidableEq

structure Record where
  format : Format
  claim : String
  binding : String
  inputs : Inputs
  expected : Option Nat
  observation : Option Result
  graph : Graph

private def digest : Wire.Read String := do
  let cs ← Wire.text
  guard (cs.length == 64 && cs.all fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102))
  return String.ofList (cs.map Char.ofNat)

private def location : Wire.Read Location := do return (← Wire.uint,← Wire.opt Wire.uint)

private def trap : Wire.Read Nat := do
  match String.ofList ((← Wire.text).map Char.ofNat) with
  | "integer_overflow" => return 0
  | "division_by_zero" => return 1
  | "shift_out_of_bounds" => return 2
  | "bounds_check" => return 3
  | "requires_violation" => return 4
  | "ensures_violation" => return 5
  | "assertion_failed" => return 8
  | _ => failure

private def observation (views : Bool) : Wire.Read (Option Nat × Result) := do
  match ← Wire.tag (if views then 2 else 3) with
  | 0 =>
    let a ← Wire.u64
    let b ← Wire.u64
    guard (a ≠ b)
    if views then Wire.expect 0
    return (some a,.normal b)
  | 1 =>
    let k ← trap
    let site ← location
    let clause ← if views then Wire.opt location else pure none
    guard ((k == 4) == clause.isSome)
    return (none,.trap k site clause)
  | _ => return (none,.trap 4 (← location) (some (← location)))

private def contract (subject : String) : Wire.Read Record := do
  let tag ← Wire.tag 2
  let xs ← Wire.vec 64 Wire.u64
  let mut obs := none
  if tag == 1 then
    let (none,r) ← observation false | failure
    obs := some r
  return ⟨.contract,"",subject,xs.map Arg.u64,none,obs,[]⟩

private def word : Wire.Read Ty := do
  let w ← Wire.uint 64
  let sign ← Wire.tag 2
  match w,sign with
  | 8,0 => return .u8
  | 16,0 => return .u16
  | 32,0 => return .u32
  | 64,0 => return .u64
  | 64,1 => return .i64
  | _,_ => failure

private def argument : Wire.Read Arg := do
  match ← Wire.tag 4 with
  | 0 => return .u32 (← Wire.uint)
  | 1 => return .u64 (← Wire.u64)
  | k =>
    let size ← if k == 3 then some <$> Wire.uint else pure none
    let xs ← Wire.vec 16384 Wire.uint
    guard (size.all (· == xs.length))
    return .view size xs

private def header (views : Bool) : Wire.Read Record := do
  let claim ← digest
  let impl ← digest
  let (fmt,xs,want,got,ty) ← if views then do
    let t := if (← Wire.tag 2) == 0 then Ty.u32 else .u64
    let (a,b) ← observation true
    let args ← Wire.vec 64 argument
    guard (args.any fun x => x.ty.isView)
    pure (Format.views t,args,a,b,t)
  else do
    let args ← Wire.vec 8 do
      let t ← word
      let n ← Wire.uint (2^t.bits-1)
      pure (t,Arg.u64 n)
    guard (!args.isEmpty && (args.map (·.1.width)).sum ≤ 64)
    let t ← word
    let (a,b) ← observation false
    pure (Format.scalar (args.map Prod.fst) t,args.map Prod.snd,a,b,t)
  if let .normal b := got then guard (b < 2^ty.bits && want.all (· < 2^ty.bits))
  return ⟨fmt,claim,impl,xs,want,some got,[]⟩

private def field (b : ByteArray) (i cap : Nat) : Option (ByteArray × Nat) := do
  let (n,j) ← Frame.uintAt b i cap
  guard (n > 0 ∧ j+n ≤ b.size)
  return (b.extract j (j+n),j+n)

private def exact (b : ByteArray) (r : Wire.Read Record) : Option Record := do
  let (h,[]) ← r.run (b.data.toList.map UInt8.toNat) | none
  return h

private def octets (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def readFrame (b : ByteArray) (requested : Option String) : Except String Record := do
  let bad := ReplayCheck.frameError Graph.maxFuel
  unless 39 ≤ b.size ∧ b.size ≤ Frame.maxGraphBytes do throw (bad "counterexample size")
  let data := b.extract 0 (b.size-32)
  let magic := data.extract 0 4
  let check := fun (binding : String) => do
    let expected := requested.getD binding
    unless intact ((sha256 data).data.toList.map UInt8.toNat)
        ((b.extract data.size b.size).data.toList.map UInt8.toNat)
        (octets binding) (octets expected) do
      if binding != expected then throw "counterexample binding"
      throw (bad "counterexample checksum")
  if magic == "OCV1".toUTF8 then
    unless 70 ≤ b.size ∧ b.size ≤ 16384 do throw (bad "OCV1 size")
    let subject := BIR.Pin.hex (data.extract 4 36)
    check subject
    let some r := exact (data.extract 36 data.size) (contract subject) | throw (bad "OCV1 record")
    return r
  let views := magic == "OCV3".toUTF8
  unless views || magic == "OCV2".toUTF8 do throw (bad "counterexample format")
  let some (h,j) := field data 4 (if views then 16384 else 1024) | throw (bad "header length")
  let some record := exact h (header views) | throw (bad "counterexample header")
  check record.binding
  let some (s,k) := field data j Frame.maxGraphBytes | throw (bad "statement length")
  let some (p,l) := field data k Frame.maxGraphBytes | throw (bad "proof length")
  unless l = data.size do throw (bad "trailing counterexample bytes")
  let g ← (Frame.decodeGraph s p).mapError bad
  return {record with graph := g}

def read (b : ByteArray) (requested : Option String := none) : Option Record :=
  (readFrame b requested).toOption

private def trapNumber : Trap → Nat
  | .overflow => 0
  | .divisionByZero => 1
  | .shiftOutOfBounds => 2
  | .bounds => 3
  | .requiresClause => 4
  | .ensuresClause => 5

def select (b : ByteArray) (claim : String) (fmt : Format) (xs : Inputs) (observed : Failure)
    (clause : Option Location := none) : Option Graph := do
  let h ← read b
  guard (h.format = fmt ∧ h.claim = claim ∧ h.inputs = xs)
  match observed with
  | .mismatch a v => guard (clause = none ∧ h.expected = some a ∧ h.observation = some (.normal v))
  | .trap k i => guard (h.observation = some (.trap (trapNumber k) (0,i) clause))
  return h.graph

def decode (b : ByteArray) (claim : String) (result : Ty) (xs : Inputs) (observed : Failure)
    (clause : Option Location := none) : Option Graph :=
  select b claim (.views result) xs observed clause

def scalar (b : ByteArray) (claim : String) (x : Nat) (observed : Failure) : Option Graph :=
  select b claim (.scalar [.i64] .i64) [.u64 x] observed

/- Keep the authority separate from the record, including the choice
   between a totality claim and a mathematical specification. -/
-- Keep the generated constructor laws independent of the I/O adapter's
-- JSON object ordering. The command-line consumer still uses Lean.Json.
inductive PolicyFor (Manifest : Type) where
  | contract
  | total (leaf : Option String)
  | manifest (hash : String) (file : Manifest) (segment : Nat) (leaf : Option String)
  | reference (hash name binding : String) (wire : List Nat) (domain : Reference.Interval) (witness : Nat)

structure RequestFor (Manifest : Type) where
  entry : String
  platform : String
  binding : String
  inputs : Inputs
  policy : PolicyFor Manifest
  steps : Nat := 100000

abbrev Policy := PolicyFor Lean.Json
abbrev Request := RequestFor Lean.Json

private def linked (wire : List Nat) (entry platform : String) : Option (V31.Module × Entry.Signature) := do
  let m ← V31.decodeModule wire
  let s ← Entry.select m (octets entry)
  guard (Validate.plainEntry m && s.target == octets platform && m.entry == 0)
  return (m,s)

private def fits (a : Entry.Atom) (n : Nat) :=
  match a with
  | .unit => n == 0
  | .boolean => n < 2
  | .number t => n < t.modulus
  | .float _ => false

private def scalarEntry (m : V31.Module) (s : Entry.Signature) (xs : Inputs) (mode : Mode) :
    Option Config := do
  guard (s.abi = .report ∧ s.inputs.length = xs.length)
  let [f] := m.frames.filter (·.fn.id == m.entry) | none
  let mut slots := []
  for param in f.fn.params, input in s.inputs, x in xs do
    let .u64 n := x | none
    guard (fits input.atom n)
    slots := (param.slot,Datum.word n)::slots
  let frame : BIR.Frame Datum := ⟨0,0,fun | .slot i => slots.lookup i | _ => none⟩
  return (.run ⟨m.entry,frame,[]⟩,{memory := .empty,mode})

private def scalarType (s : Entry.Signature) : Option Format := do
  let params ← s.inputs.mapM fun i => do
    let .number t := i.atom | none
    Scalar.integer t
  let .number r := s.result | none
  return .scalar params (← Scalar.integer r)

-- Blood's locations use frame indices. The packet interpreter follows
-- definition ids, which need not coincide with physical frame order.
private def resolve (m : V31.Module) (l : Location) : Option Location := do
  return ((← Wire.itemAt m.frames l.1).fn.id,l.2)

private def observed (m : V31.Module) (r : Record) (entry : Config) (q : Request) : Option Point := do
  let result ← match r.observation with
    | some (.trap k site clause) => do
      let failed ← clause.mapM (resolve m)
      pure (.trap k (← resolve m site) failed)
    | some (.normal v) => pure (.normal v)
    | none => run (code m) q.steps entry
  let x : Point := ⟨r.inputs,r.expected,result⟩
  guard (confirm (code m) q.steps entry q.inputs x)
  return x

private def viewEntry (wire : List Nat) (entry : String) (leaf : Option String)
    (result : Ty) (xs : Inputs) : Bool :=
  (Immutable.decode wire).any fun p =>
    decide (p.main.name = octets entry ∧ p.leaves.map (·.2.name) = leaf.toList.map octets ∧
      p.main.result = result ∧ Total.eligible p xs)

-- Subject keys in the theorem names are encoded as unpadded base32.
-- All binding components below are fixed ASCII tags or 64 hex digits.
private def key (parts : List String) : ByteArray :=
  sha256 (parts.foldl (fun b s => b.push s.utf8ByteSize.toUInt8 ++ s.toUTF8) ByteArray.empty)

private def label (hash : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567".toList.toArray
  let mut out := ""
  let mut bits := 0
  let mut acc := 0
  for b in hash.data do
    bits := bits + 8
    acc := acc * 256 + b.toNat
    for _ in List.range 2 do
      if bits < 5 then break
      bits := bits - 5
      out := out.push alphabet[acc / 2^bits]!
      acc := acc % 2^bits
  if bits != 0 then out := out.push alphabet[acc * 2^(5-bits)]!
  return out

private def pair (hash left right : String) :=
  key ["oath.reference.pair.v1",hash,left,right]

private def roles (g : Graph) (subject : ByteArray) (names : List String) : Bool :=
  g.getLast?.any fun part =>
    part.spec.map (·.name) == names.map (· ++ "_" ++ label subject)

private def direct (q : Request) (r : Record) (s : Entry.Signature) (x : Point)
    (hash name left : String) (ref : List Nat) (d : Reference.Interval) (w : Nat) : Option Unit := do
  let [.u64 n] := x.inputs | none
  let (m,l) ← linked ref name q.platform
  guard (l = s ∧ r.claim = hash ∧ d.inside n ∧ d.inside w)
  let .scalar [a] b := r.format | none
  let c : Reference.Request := ⟨octets name,octets name,a,b,d,w⟩
  let budget := if Recursion.Direct.libraries r.graph then 128 else 512
  guard (roles r.graph (pair hash left left) ["entry"])
  guard (BIR.Pin.verify (.reference c ref) (.direct c) hash {wire := ref, other := ref, budget} r.graph)
  let start ← scalarEntry m l x.inputs .frozen
  let .normal want ← run (code m) q.steps start | none
  guard (x.expected.all (fun a => decide (a = want)))

-- Reconstruct the public roles from the consumer's selected occurrence.
-- A bare OCV3 has only the representation root. It cannot certify a
-- mismatch, even with a perfectly well-typed extra equality.
private def verifyPoint (q : Request) (wire : List Nat) (r : Record)
    (m : V31.Module) (s : Entry.Signature) : Option Point := do
  let g := r.graph
  let root := Graph.statements g
  match r.format,q.policy with
  | .contract,.contract =>
    let initial ← scalarEntry m s q.inputs .contract
    observed m r initial q
  | .views result,.total leaf =>
    let subject := key ["oath.views.total.v1",q.binding]
    guard (viewEntry wire q.entry leaf result q.inputs && r.expected.isNone &&
      roles g subject ["domain"] && r.claim == BIR.Pin.hex subject &&
      g.getLast?.any (fun seg => seg.deps.head? == some 2) && Immutable.pinned root &&
      decide (rootAt root (root.length-1) = some (holdsT (legal (actual q.inputs)))))
    observed m r (start q.inputs) q
  | .scalar ..,.reference hash name left ref d w =>
    guard (scalarType s = some r.format)
    let initial ← scalarEntry m s q.inputs .frozen
    let x ← observed m r initial q
    direct q r s x hash name left ref d w
    return x
  | fmt,.manifest hash file segment leaf =>
    let names := if r.expected.isSome then ["domain","expected"] else ["domain"]
    guard (r.claim == hash && roles g (key ["oath.binding.v1",hash,q.binding]) names)
    let selection : Validate.Selection := ⟨hash,q.platform,q.entry,leaf,segment⟩
    match fmt with
    | .scalar params result =>
      guard (scalarType s = some fmt)
      let .ok (d,f) := Validate.wordPoint selection file g params result | none
      let initial ← scalarEntry m s q.inputs .frozen
      let x ← observed m r initial q
      guard (g.head?.any (fun seg => seg.deps.isEmpty && seg.spec.length == 202) &&
        scalarRoots ⟨d,f⟩ x root)
      return x
    | .views result =>
      let .ok ⟨.immutable c _,_⟩ := Validate.select selection file g | none
      guard (viewEntry wire q.entry leaf result q.inputs && c.result == result &&
        BIR.Pin.viewHash root c == some hash)
      let x ← observed m r (start q.inputs) q
      guard (viewRoots c x root)
      return x
    | .contract => none
  | _,_ => none

-- OCV1 has no proof graph. For OCV2 and OCV3 propagate the first frame
-- or checker refusal before interpreting any of the public roots.
def verifyDetailed (q : Request) (wire : List Nat) (b : ByteArray) : Except String Point := do
  let subject ← match q.policy with
    | .reference hash _ left .. => do
      for s in [hash,left,q.binding] do
        unless s.length == 64 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
          throw "counterexample binding"
      pure (BIR.Pin.hex (pair hash left q.binding))
    | _ => pure q.binding
  let r ← readFrame b (some subject)
  unless q.steps ≤ 100000 ∧ q.inputs = r.inputs do throw "counterexample point or step limit"
  let some (m,s) := linked wire q.entry q.platform | throw "counterexample entry or platform"
  if r.format != .contract then
    let _ ← (ReplayCheck.runGraph Graph.maxFuel r.graph).mapError ReplayCheck.Diagnostic.render
  let some x := verifyPoint q wire r m s | throw "counterexample domain, roots or execution"
  return x

def verify (q : Request) (wire : List Nat) (b : ByteArray) : Option Point :=
  (verifyDetailed q wire b).toOption

end Oath.BIR.Generic.OCV
