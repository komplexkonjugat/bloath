import OathKernel.Cert

/- The public half of kernel/encode.blood. A Frame stores the absolute
   descriptor IDs: the next free ID denotes a fresh node, and a smaller
   ID denotes an explicit reuse. The consumer supplies no proof rows. -/
namespace OathKernel.Native
open GraphCheck

set_option backward.match.sparseCases false

abbrev PublicModule := GraphCheck.Part

structure NativeStatement where
  expected : Subject
  modules : List PublicModule

private structure DictionaryWriter where
  dict : Table
  tags : Array UInt8
  ids : List Bytes := []

-- Check the relocated head and both masks even for a reused cell. Emit
-- the bitmap in local order and the explicit u32 references after it.
private def writeNode (f : Frame) (t : Table) (w : DictionaryWriter) (i : Nat) :
    Option DictionaryWriter := do
  let j := ref f.names i
  let fresh := j == w.dict.size
  let dict ← entry f.names t w.dict i
  if fresh then return {w with dict}
  let tags := w.tags.modify (i/8) fun b => b + UInt8.ofNat (2^(i%8))
  return ⟨dict,tags,Cert.le 4 j :: w.ids⟩

private structure Encoder where
  scopes : Scopes := #[]
  keys : List Key := []
  edges : Nat := 0
  rows : Nat := 0
  ticks : Nat := 0
  dict : Table := #[]
  exports : Net := #[]
  chunks : List Bytes := []

private def writeFrame (owner : Nat) (scope : Scope) (s : Encoder) (f : Frame) :
    Option Encoder := do
  let p := f.publicRows.length
  let u := f.names.size
  let g := f.sources.size
  let rows := s.rows + p
  let ticks := s.ticks + publicCharge owner p u g
  guard (p = u+g+1 ∧ p < cap ∧ g ≤ 64 ∧ rows ≤ rowCap ∧ ticks ≤ workCap)
  guard (bounded f.publicRows && f.sources.all (· != 0))
  let req ← load f.publicRows
  guard (req.nodes.size = u ∧ req.grants.size = g)
  -- Only the public part of a vertex participates in `wired`. This net
  -- is local to the encoder and cannot supply evidence to the checker.
  let x : Vertex := ⟨owner,scope.order,f,[],req,0⟩
  guard (wired s.exports x)
  let w ← (List.range u).foldlM (writeNode f req.nodes)
    {dict := s.dict, tags := Array.replicate (mapBytes u) 0}
  let chunk := JobAdapter.counts p u g ++ statement f.publicRows ++
    w.tags.toList ++ w.ids.reverse.flatten ++ f.sources.toList.flatMap (Cert.le 2)
  return {s with rows, ticks, dict := w.dict, exports := s.exports.push x,
                 chunks := chunk :: s.chunks}

private def writeModule (s : Encoder) (m : PublicModule) : Option Encoder := do
  let owner := s.scopes.size
  let edges := s.edges + m.deps.length
  let ticks := s.ticks + scopeCharge owner m.deps.length
  guard (m.deps.length ≤ owner ∧ edges ≤ edgeCap ∧ ticks ≤ workCap ∧
    0 < m.frames.length ∧ s.exports.size + m.frames.length ≤ frameCap)
  let scope ← newScope s.scopes m.deps
  let key := m.key s.keys
  guard (!repeated s.keys key)
  let head := Cert.le 2 m.deps.length ++ Cert.le 2 m.frames.length ++ m.deps.flatMap (Cert.le 2)
  m.frames.foldlM (writeFrame owner scope)
    {s with edges, ticks, scopes := s.scopes.push scope, keys := key :: s.keys,
            chunks := head :: s.chunks}

private def encodeGraph (s : NativeStatement) : Option (Bytes × Bytes) := do
  let n := s.modules.length
  guard (0 < n ∧ n ≤ moduleCap)
  let enc ← s.modules.foldlM writeModule {}
  let last ← enc.scopes.back?
  guard (last.order = List.range n)
  let root ← enc.exports.back?
  let pin := [71,3] ++ Cert.le 2 n ++ enc.chunks.reverse.flatten
  guard (pin.length ≤ byteCap)
  return (pin,body root.frame.publicRows)

/-- Reconstruct the consumer pin and public root from the ordered modules.
    Even an unused external source invalidates the job. -/
def NativeStatement.job (s : NativeStatement) : Option JobAdapter.ByteJob :=
  (encodeGraph s).map fun (pin,root) => ⟨s.expected,pin,root⟩

theorem NativeStatement.job_subject {s : NativeStatement} {b : JobAdapter.ByteJob}
    (h : s.job = some b) : b.expected = s.expected := by
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

end OathKernel.Native
