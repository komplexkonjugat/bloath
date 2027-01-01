import OathKernel.Dependent.Bridge
import OathKernel.Cert
import OathKernel.Codec

/- Wire decoders and replayers for OKS1/OMS1 surface statement graphs,
   OKP1 proof-graph certificates (raw G 03 and Codec C/D), and full OKC1
   certificate payload verification. All acceptance strictly passes through
   `OathKernel.GraphCheck.checkGraph` and `OathKernel.Dependent.replay_derives`. -/
namespace Oath.BIR.KernelWire

open Oath
open OathKernel
open OathKernel.GraphCheck (Evidence checkGraph byteCap workCap)

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

def maxOksBytes : Nat := 4194304
def maxOmsBytes : Nat := 524288
def maxOkpBytes : Nat := byteCap + 40
def maxOkcBytes : Nat := 117 + 2 * byteCap

private structure Pos where
  data : ByteArray
  pos : Nat

private abbrev ByteRead := StateT Pos Option

private def readByte : ByteRead UInt8 := do
  let c ← StateT.get
  let some b := c.data[c.pos]? | failure
  StateT.set (Pos.mk c.data (c.pos + 1))
  return b

private def readBytes (n : Nat) : ByteRead ByteArray := do
  let c ← StateT.get
  guard (n ≤ c.data.size - c.pos)
  let out := c.data.extract c.pos (c.pos + n)
  StateT.set (Pos.mk c.data (c.pos + n))
  return out

private def readLEB (limit : Nat) : ByteRead Nat := do
  let mut n := 0
  for i in [:5] do
    let b ← readByte
    guard (i == 0 || b != 0)
    n := n + ((b.toNat % 128) <<< (7 * i))
    guard (n ≤ limit)
    if b.toNat < 128 then return n
  failure

private def expectMagic (bs : List UInt8) : ByteRead Unit := do
  let got ← readBytes bs.length
  guard (got.data.toList == bs)

private def readPrim : ByteRead Prim := do
  match ← readLEB 24 with
  | 0 => return .nat      | 1 => return .zero      | 2 => return .succ
  | 3 => return .natElim  | 4 => return .vector    | 5 => return .nil
  | 6 => return .cons     | 7 => return .vecElim   | 8 => return .id
  | 9 => return .refl     | 10 => return .idElim   | 11 => return .sigma
  | 12 => return .pair    | 13 => return .first    | 14 => return .second
  | 15 => return .bool    | 16 => return .yes      | 17 => return .no
  | 18 => return .boolElim | 19 => return .boolElim1
  | 20 => return .list    | 21 => return .empty    | 22 => return .link
  | 23 => return .listElim | 24 => return .listElim1
  | _ => failure

private def readNode : ByteRead Node := do
  match ← readLEB 6 with
  | 0 => return .var (← readLEB 0xffffffff)
  | 1 => return .univ (← readLEB 0xffffffff)
  | 2 => return .pi (← readLEB 0xffffffff) (← readLEB 0xffffffff)
  | 3 => return .lam (← readLEB 0xffffffff) (← readLEB 0xffffffff)
  | 4 => return .app (← readLEB 0xffffffff) (← readLEB 0xffffffff)
  | 5 => return .con (← readPrim)
  | 6 => return .glob (← readLEB 0xffffffff)
  | _ => failure

private def readTable (budget : Nat) : ByteRead (Terms × Nat) := do
  let count ← readLEB (min budget 8192)
  guard (0 < count)
  let mut nodes : Array Node := Array.mkEmpty count
  for _ in [:count] do
    nodes := nodes.push (← readNode)
  return (nodes.toList, budget - count)

private def lebEncodeFuel : Nat → Nat → Bytes
  | 0, n => [UInt8.ofNat (n % 128)]
  | fuel + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (128 + n % 128) :: lebEncodeFuel fuel (n / 128)

private def lebEncode (n : Nat) : Bytes := lebEncodeFuel 5 n

private def lengthPrefixed (bs : Bytes) : Bytes :=
  lebEncode bs.length ++ bs

private def moduleIdentity (ctx loc : Bytes) : Bytes :=
  let tag := "oath.module.v1".toUTF8.data.toList
  Cert.digest (lengthPrefixed tag ++ lengthPrefixed ctx ++ lengthPrefixed loc)

/-- Decode a canonical `OMS1` surface module byte array. -/
def decodeOMS1 (raw : Bytes) (declCap := 512) (nodeCap := 32768) : Option Oath.Module := do
  guard (raw.length ≤ maxOmsBytes)
  let data : ByteArray := ⟨raw.toArray⟩
  let (m, final) ← (do
    expectMagic [79, 77, 83, 1]
    let count ← readLEB (min declCap 512)
    guard (0 < count)
    let mut left := min nodeCap 32768
    let mut decls : Array Declaration := Array.mkEmpty count
    for _ in [:count] do
      let nameLen ← readLEB 64
      guard (0 < nameLen)
      let nameBytes ← readBytes nameLen
      let some name := String.fromUTF8? nameBytes | failure
      guard (Oath.validLabel name)
      let (stmt, l1) ← readTable left
      left := l1
      let hasDef ← readByte
      let defn ← match hasDef.toNat with
        | 0 => pure none
        | 1 =>
          let (d, l2) ← readTable left
          left := l2
          pure (some d)
        | _ => failure
      decls := decls.push ⟨name, stmt, defn⟩
    let list := decls.toList
    guard ((list.map Declaration.name).eraseDups.length == list.length)
    return list : ByteRead Oath.Module).run ⟨data, 0⟩
  guard (final.pos == data.size && Oath.bounded m [])
  return m

/-- Decode a canonical `OKS1` surface statement graph, verifying every
    `oath.module.v1` SHA-256 identity, dependency scope, topology postorder,
    and the trailing root identity. -/
def decodeOKS1 (raw : Bytes) : Option Oath.Graph := do
  guard (raw.length ≤ maxOksBytes)
  let data : ByteArray := ⟨raw.toArray⟩
  let (g, final) ← (do
    expectMagic [79, 75, 83, 1]
    let count ← readLEB Graph.maxModules
    guard (0 < count)
    let mut ids : Array Bytes := #[]
    let mut scopes : GraphCheck.Scopes := #[]
    let mut edgesLeft := Graph.maxEdges
    let mut declsLeft := Graph.maxDeclarations
    let mut nodesLeft := Graph.maxNodes
    let mut segments : Array Segment := Array.mkEmpty count
    for i in [:count] do
      let id := (← readBytes 32).data.toList
      guard (!ids.contains id)
      let depCount ← readLEB (min edgesLeft Graph.maxModules)
      edgesLeft := edgesLeft - depCount
      let ctxBytes ← readBytes (32 * depCount)
      let mut deps : Array Nat := Array.mkEmpty depCount
      for j in [:depCount] do
        let depId := (ctxBytes.extract (32 * j) (32 * j + 32)).data.toList
        let some idx := ids.findIdx? (· == depId) | failure
        deps := deps.push idx
      let depList := deps.toList
      let some sc := GraphCheck.newScope scopes depList | failure
      if i + 1 == count then
        guard (sc.order == List.range count)
      scopes := scopes.push sc
      let locLen ← readLEB maxOmsBytes
      let locBytes := (← readBytes locLen).data.toList
      guard (moduleIdentity ctxBytes.data.toList locBytes == id)
      let some spec := decodeOMS1 locBytes declsLeft nodesLeft | failure
      let usedNodes := (spec.map fun d => d.statement.length + (d.definition.getD []).length).sum
      guard (spec.length ≤ declsLeft && usedNodes ≤ nodesLeft)
      declsLeft := declsLeft - spec.length
      nodesLeft := nodesLeft - usedNodes
      ids := ids.push id
      segments := segments.push ⟨depList, spec, []⟩
    let root := (← readBytes 32).data.toList
    guard (ids[count - 1]? == some root)
    return segments.toList : ByteRead Oath.Graph).run ⟨data, 0⟩
  guard (final.pos == data.size)
  return g

/-- Open an `OKP1` proof-graph certificate, validating header, length, and SHA-256. -/
def openOKP1 (raw : Bytes) : Option Codec.Streams := do
  guard (40 < raw.length && raw.length ≤ maxOkpBytes)
  guard (raw.take 4 == [79, 75, 80, 49])
  let stop := raw.length - 32
  let n := Cert.uint raw 4 4
  guard (0 < n && 8 + n < stop)
  guard (Cert.digest (raw.take stop) == raw.drop stop)
  return ((raw.drop 8).take n, (raw.drop (8 + n)).take (stop - 8 - n))

/-- Expand raw `G 03` (71) or compact Codec C (28) / Codec D (29) proof-graph streams. -/
def expandStreams (budget : Nat) (s : Codec.Streams) : Option Codec.Streams :=
  match s.1.head? with
  | some 71 => some s
  | some 28 => Codec.expand .C budget s
  | some 29 => Codec.expand .D budget s
  | _ => none

-- Untrusted surface recovery from grant-free, fresh-dictionary `G 03` subject rows,
-- mirroring `proof/graph_replay.blood`. Soundness is established exclusively by
-- re-running `OathKernel.Dependent.replay`.
private def shortAt (bs : ByteArray) (i : Nat) : Option Nat := do
  let a ← bs[i]?
  let b ← bs[i + 1]?
  return a.toNat + 256 * b.toNat

private def forkAt (rows : ByteArray) (i : Nat) : Option (Nat × Nat) := do
  let p := 13 * i
  guard (p + 13 ≤ rows.size)
  let op ← rows[p]?
  guard (op.toNat == 2)
  return (← shortAt rows (p + 1), ← shortAt rows (p + 3))

private def decodeNumber (rows : ByteArray) (start : Nat) : Option Nat := Id.run do
  let mut i := start
  let mut out := 0
  for bit in [:16] do
    if i == 0 then return some out
    let some (digit, rest) := forkAt rows i | return none
    if digit != 0 then
      let some (a, b) := forkAt rows digit | return none
      if a != 0 || b != 0 then return none
    let step := if digit == 0 then 1 else 2
    out := out + (step <<< bit)
    i := rest
  if i != 0 || out > 65535 then return none
  return some out

private def decodeGraphPrim : Nat → Option Prim
  | 0 => some .nat      | 1 => some .zero      | 2 => some .succ
  | 3 => some .natElim  | 4 => some .vector    | 5 => some .nil
  | 6 => some .cons     | 7 => some .vecElim   | 8 => some .id
  | 9 => some .refl     | 10 => some .idElim   | 11 => some .sigma
  | 12 => some .pair    | 13 => some .first    | 14 => some .second
  | 15 => some .bool    | 16 => some .yes      | 17 => some .no
  | 18 => some .boolElim | 19 => some .boolElim1
  | 20 => some .list    | 21 => some .empty    | 22 => some .link
  | 23 => some .listElim | 24 => some .listElim1
  | _ => none

private def findEntry (xs : List (Nat × Nat)) (k : Nat) : Option Nat :=
  match xs with
  | [] => none
  | (a, b) :: rest => if a == k then some b else findEntry rest k

private structure TermBuf where
  seen : List (Nat × Nat) := []
  nodes : Array Node := #[]

private def recoverTerm (rows : ByteArray) (slots : Array (Option Nat)) :
    Nat → Nat → TermBuf → Option (Nat × TermBuf)
  | 0, _, _ => none
  | fuel + 1, i, buf => do
    if let some j := findEntry buf.seen i then return (j, buf)
    let (tag, arg) ← forkAt rows i
    let kind ← decodeNumber rows tag
    let (node, buf') ← match kind with
      | 0 => pure (Node.var (← decodeNumber rows arg), buf)
      | 1 => pure (Node.univ (← decodeNumber rows arg), buf)
      | 2 => pure (Node.con (← decodeGraphPrim (← decodeNumber rows arg)), buf)
      | 3 =>
        let g ← decodeNumber rows arg
        let some (some mapped) := slots[g]? | none
        pure (Node.glob mapped, buf)
      | 4 | 5 | 6 =>
        let (a, b) ← forkAt rows arg
        let (x, b1) ← recoverTerm rows slots fuel a buf
        let (y, b2) ← recoverTerm rows slots fuel b b1
        let n := if kind == 4 then Node.app x y else if kind == 5 then Node.pi x y else Node.lam x y
        pure (n, b2)
      | _ => none
    guard (buf'.nodes.size < 8192)
    let j := buf'.nodes.size
    return (j, ⟨(i, j) :: buf'.seen, buf'.nodes.push node⟩)

private def decodeLabel (rows : ByteArray) (start : Nat) : Option String := Id.run do
  let mut cur := start
  let mut bs : Array UInt8 := #[]
  for _ in [:65] do
    if cur == 0 then
      return String.fromUTF8? ⟨bs⟩
    let some (c, rest) := forkAt rows cur | return none
    let some v := decodeNumber rows c | return none
    if bs.size == 64 || v > 127 then return none
    bs := bs.push (UInt8.ofNat v)
    cur := rest
  return none

private def recoverDecl (rows : ByteArray) (slots : Array (Option Nat)) (subject : Nat) :
    Option (Declaration × Option Terms) := do
  let (tag, named) ← forkAt rows subject
  let role ← decodeNumber rows tag
  guard (role == 7 || role == 8)
  let (labelRow, args) ← forkAt rows named
  let name ← decodeLabel rows labelRow
  let (tyRow, bodyRow) ← forkAt rows args
  let (_, tyBuf) ← recoverTerm rows slots 128 tyRow {}
  let (_, bodyBuf) ← recoverTerm rows slots 128 bodyRow {}
  if role == 7 then
    return (⟨name, tyBuf.nodes.toList, some bodyBuf.nodes.toList⟩, none)
  else
    return (⟨name, tyBuf.nodes.toList, none⟩, some bodyBuf.nodes.toList)

/-- Recover an untrusted `Oath.Graph` from a checked grant-free `G 03` pin stream. -/
def recoverSubjects (pin : Bytes) : Option Oath.Graph := do
  let data : ByteArray := ⟨pin.toArray⟩
  guard (4 ≤ data.size && data[0]?.map (·.toNat) == some 71 && data[1]?.map (·.toNat) == some 3)
  let modCount ← shortAt data 2
  let mut pos := 4
  let mut scopes : GraphCheck.Scopes := #[]
  let mut starts : Array Nat := #[0]
  let mut segments : Array Segment := Array.mkEmpty modCount
  for owner in [:modCount] do
    let e ← shortAt data pos
    let n ← shortAt data (pos + 2)
    guard (n ≤ 512)
    pos := pos + 4
    let mut deps : Array Nat := Array.mkEmpty e
    for _ in [:e] do
      deps := deps.push (← shortAt data pos)
      pos := pos + 2
    let depList := deps.toList
    let some sc := GraphCheck.newScope scopes depList | none
    let prevStart := starts[owner]!
    let total := prevStart + n
    starts := starts.push total
    let mut slots : Array (Option Nat) := Array.replicate total none
    let mut next := 0
    for i in sc.order do
      let lo := starts[i]!
      let hi := starts[i + 1]!
      for j in [lo:hi] do
        slots := slots.setIfInBounds j (some next)
        next := next + 1
    scopes := scopes.push sc
    let mut spec : Array Declaration := Array.mkEmpty n
    let mut proofs : Array Terms := #[]
    for _ in [:n] do
      let u ← shortAt data (pos + 2)
      let g ← shortAt data (pos + 4)
      guard (g == 0)
      pos := pos + 8
      let stop := pos + 13 * u
      guard (stop + 13 ≤ data.size)
      let rows := data.extract pos stop
      let subj ← shortAt data (stop + 5)
      let (d, prf) ← recoverDecl rows slots subj
      spec := spec.push d
      if let some p := prf then proofs := proofs.push p
      pos := stop + 13
      let mapBytes := (u + 7) / 8
      guard (pos + mapBytes ≤ data.size)
      for k in [:mapBytes] do
        guard (data[pos + k]!.toNat == 0)
      pos := pos + mapBytes
    segments := segments.push ⟨depList, spec.toList, proofs.toList⟩
  guard (pos == data.size)
  return segments.toList

theorem checked_of_graphDerivable {g : Oath.Graph} (h : Oath.GraphDerivable g) :
    ∃ D, BIR.Generic.Checked (Oath.Graph.statements g) D := by
  obtain ⟨_, _, E, _, d⟩ := h
  exact ⟨Oath.Model.interpretation E, BIR.checked_interface d⟩

/-- Replay expanded `G 03` `(pin, proof)` streams and carry the erased
    `Oath.GraphDerivable` witness in a single `Dependent.replay` pass. -/
def replayRawChecked (budget : Nat) (pin proof : Bytes) (expected : Option Oath.Graph := none) :
    Option ({ g : Oath.Graph // Oath.GraphDerivable g } × Evidence) := do
  let e ← checkGraph budget pin proof
  guard e.residual.isEmpty
  let recovered ← recoverSubjects pin
  let g ← match expected with
    | none => some recovered
    | some exp => do
      guard (exp.length == recovered.length)
      let merged := (exp.zip recovered).map fun (a, b) =>
        if a.deps == b.deps then some (Segment.mk a.deps a.spec b.proofs) else none
      merged.mapM id
  match hr : Dependent.replay g budget pin proof with
  | none => none
  | some ⟨e', _, _, _⟩ =>
    have hsome : (Dependent.replay g budget pin proof).isSome = true := by rw [hr]; rfl
    have hok : Oath.GraphDerivable g := by
      obtain ⟨_, _, _, dg, _⟩ := Dependent.replay_derives hsome
      exact dg
    some (⟨g, hok⟩, e')

/-- Replay expanded `G 03` `(pin, proof)` streams, optionally pinning every module's
    `deps` and `spec` to the consumer's `OKS1` graph, and verify via
    `OathKernel.Dependent.replay` (which establishes `_root_.Oath.GraphDerivable g`). -/
def replayRaw (budget : Nat) (pin proof : Bytes) (expected : Option Oath.Graph := none) :
    Option (Oath.Graph × Evidence) :=
  (replayRawChecked budget pin proof expected).map fun (⟨g, _⟩, e) => (g, e)

/-- Open an `OKP1` certificate, expand Codec C/D if needed, verify zero residual
    obligations through `OathKernel.GraphCheck.checkGraph`, and replay against
    the optional consumer-pinned `OKS1` statement graph via `OathKernel.Dependent.replay`. -/
def replayOKP1 (budget : Nat) (raw : Bytes) (expected : Option Oath.Graph := none) :
    Option (Oath.Graph × Evidence) := do
  let s ← openOKP1 raw
  let (pin, proof) ← expandStreams budget s
  replayRaw budget pin proof expected

/-- Open and replay an `OKP1` certificate, returning the erased `Oath.GraphDerivable` witness. -/
def replayOKP1Checked (budget : Nat) (raw : Bytes) (expected : Option Oath.Graph := none) :
    Option ({ g : Oath.Graph // Oath.GraphDerivable g } × Evidence) := do
  let s ← openOKP1 raw
  let (pin, proof) ← expandStreams budget s
  replayRawChecked budget pin proof expected

/-- Verify an `OKC1` certificate end-to-end: framing/checksum, Codec D expansion,
    pinned digest match, `OathKernel.GraphCheck.checkGraph`, zero residual obligations,
    and zero grant mask. -/
def checkOKC1 (budget : Nat) (raw : Bytes) : Option (Cert.Certificate × Evidence) := do
  let c ← Cert.decode_cert raw
  let (pin, proof) ← Codec.expand .D budget c.compact
  guard (Cert.digest pin == c.pinDigest)
  let e ← checkGraph budget pin proof
  guard (e.residual.isEmpty && c.mask == 0)
  return (c, e)

end Oath.BIR.KernelWire
