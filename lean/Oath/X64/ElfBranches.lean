import Oath.X64.ElfReloc

/- Structural instruction lengths for integer entry wrappers. Walk the
   complete symbol extent, including blocks after a return. This provides
   boundaries for the instruction checker, not instruction semantics. -/
namespace Oath.X64
set_option backward.match.sparseCases false

inductive Edge where
  | branch (dest : Nat)
  | call (dest : Nat)
  | indirect (slot : Nat)
  | reference (dest : Nat)
  | other

structure Boundary where
  addr : Nat
  length : Nat
  edge : Edge

namespace Boundary

private structure Prefixes where
  narrow : Bool := false
  wide : Bool := false

-- Only prefixes that leave 64-bit addressing intact are in this profile.
private def opcode (a : Bytes) (i : Nat) (p : Prefixes) :
    Nat → Option (Nat × Nat × Prefixes)
  | 0 => none
  | n+1 => do
    let b ← a.u8 i
    if b == 0x66 then opcode a (i+1) {p with narrow := true} n
    else if [0xf2,0xf3,0x2e].contains b then opcode a (i+1) p n
    else if 0x40 ≤ b && b < 0x50 then
      return (i+2,← a.u8 (i+1),{p with wide := b ≥ 0x48})
    else return (i+1,b,p)

-- Refuse operand-size overrides on transfers, even with a following
-- REX prefix. Assuming rel32 here can change the next instruction start.
private def relative (a : Bytes) (base : Nat) (p : Prefixes) (i n : Nat)
    (kind : Nat → Edge) : Option (Nat × Edge) := do
  guard (!p.narrow)
  let dest ← displacement (base+i+n) (← a.word i n) (8*n)
  return (i+n,kind dest)

private def modrm (a : Bytes) (base : Nat) (p : Prefixes) (i op imm : Nat) : Option (Nat × Edge) := do
  let m ← a.u8 i
  let mode := m/64
  let reg := m/8%8
  guard (op != 0xfe || reg ≤ 1)
  let rm := m%8
  let sib := mode != 3 && rm == 4
  let j := if sib then i+2 else i+1
  let low ← if sib then (a.u8 (i+1)).map (·%8) else some rm
  let rip := mode == 0 && rm == 5
  let disp := if mode == 1 then 1 else if mode == 2 || (mode == 0 && low == 5) then 4 else 0
  let endPos := j+disp+imm
  if op == 0xff && (reg == 2 || reg == 4) then
    guard rip
    relative a base p j 4 Edge.indirect
  else
    guard (op != 0xff || [0,1,6].contains reg)
    if rip && op != 0x11f then
      let dest ← displacement (base+endPos) (← a.u32 j) 32
      return (endPos,.reference dest)
    return (endPos,.other)

private def shape (a : Bytes) (base start : Nat) : Option (Nat × Edge) := do
  let (i,op,p) ← opcode a start {} 15
  let imm := if p.narrow && !p.wide then 2 else 4
  if [0xc3,0xc9,0xcc].contains op then
    guard (!p.narrow)
    return (i,.other)
  if (0x50 ≤ op && op ≤ 0x5f) || [0x90,0x98,0x99].contains op then return (i,.other)
  if op == 0xe8 then return ← relative a base p i 4 Edge.call
  if op == 0xe9 then return ← relative a base p i 4 Edge.branch
  if op == 0xeb || (0x70 ≤ op && op ≤ 0x7f) then return ← relative a base p i 1 Edge.branch
  if op == 0x0f then
    let b ← a.u8 i
    if 0x80 ≤ b && b ≤ 0x8f then return ← relative a base p (i+1) 4 Edge.branch
    if b == 0x0b then
      guard (!p.narrow)
      return (i+1,.other)
    guard ((0x40 ≤ b && b ≤ 0x4f) || (0x90 ≤ b && b ≤ 0x9f) ||
      [0x10,0x11,0x1e,0x1f,0x28,0x29,0x2e,0x2f,0x57,0x6e,0x6f,0x7e,0x7f,0xa3,0xaf,
        0xb6,0xb7,0xba,0xbc,0xbd,0xbe,0xbf,0xef].contains b)
    return ← modrm a base p (i+1) (256+b) (if b == 0xba then 1 else 0)
  if 0xb8 ≤ op && op ≤ 0xbf then return (i+(if p.wide then 8 else imm),.other)
  if (0xb0 ≤ op && op ≤ 0xb7) || [4,12,20,28,36,44,52,60,0x6a,0xa8].contains op then
    return (i+1,.other)
  if [5,13,21,29,37,45,53,61,0x68,0xa9].contains op then return (i+imm,.other)
  if [0x6b,0x80,0x83,0xc0,0xc1,0xc6].contains op then return ← modrm a base p i op 1
  if [0x69,0x81,0xc7].contains op then return ← modrm a base p i op imm
  if op == 0xf6 || op == 0xf7 then
    let reg := (← a.u8 i)/8%8
    guard (reg != 1)
    return ← modrm a base p i op (if reg != 0 then 0 else if op == 0xf6 then 1 else imm)
  guard ((op < 0x40 && op%8 < 4) || (op ≥ 0x84 && op ≤ 0x8b) ||
    [0x63,0x8d,0xd0,0xd1,0xd2,0xd3,0xfe,0xff].contains op)
  modrm a base p i op 0

def walk (a : Bytes) (base i : Nat) (acc : List Boundary) : Nat → Option (List Boundary)
  | 0 => if i == a.size then some acc.reverse else none
  | fuel+1 => do
    if i == a.size then return acc.reverse
    let (j,e) ← shape a base i
    guard (i < j && j ≤ i+15 && j ≤ a.size && base+j < 2^64)
    walk a base j (⟨base+i,j-i,e⟩ :: acc) fuel

def valid (l : Layout) (text : Section) (entry : Symbol) (rs : List Relocation)
    (bs : List Boundary) (b : Boundary) : Bool :=
  let localStart := fun dest => bs.any (fun t => t.addr == dest)
  inside entry.value entry.size b.addr b.length && b.length > 0 &&
  match b.edge with
  | .branch dest => localStart dest
  | .call dest =>
    if inside entry.value entry.size dest 1 then localStart dest
    else text.covers dest 1 || rs.any (fun r => r.plt == some dest)
  | .indirect slot => rs.any fun r =>
    r.site == slot && (r.kind == 6 || r.kind == 7) &&
      match r.target with
      | .service y => y.kind == 2
      | .image dest => text.covers dest 1
      | _ => false
  | .reference dest => l.loads.any (·.covers dest 1)
  | .other => true

theorem branch_target {l text entry rs bs b dest}
    (h : valid l text entry rs bs b = true) (edge : b.edge = .branch dest) :
    ∃ t ∈ bs, t.addr = dest := by
  simp only [valid,edge,Bool.and_eq_true] at h
  obtain ⟨t,mem,addr⟩ := List.any_eq_true.mp h.2
  exact ⟨t,mem,Nat.eq_of_beq_eq_true addr⟩

-- A separate walk keeps the integer profile fixed. VEX.0F scalar moves
-- and arithmetic have a ModR/M and no immediate. The length calculation
-- here is independent of the instruction decoder's Fields.
private def scalarShape (a : Bytes) (base start : Nat) : Option (Nat × Edge) := do
  let op ← a.u8 start
  if op != 0xc5 && op != 0xc4 then return ← shape a base start
  if op == 0xc4 then guard ((← a.u8 (start+1))%32 == 1)
  let j := start + (if op == 0xc5 then 2 else 3)
  let b ← a.u8 j
  guard ([0x10,0x11,0x58,0x59,0x5c,0x5e,0x6e,0x7e].contains b)
  modrm a base {} (j+1) (256+b) 0

def scalarWalk (a : Bytes) (base i : Nat) (acc : List Boundary) : Nat → Option (List Boundary)
  | 0 => if i == a.size then some acc.reverse else none
  | fuel+1 => do
    if i == a.size then return acc.reverse
    let (j,e) ← scalarShape a base i
    guard (i < j && j ≤ i+15 && j ≤ a.size && base+j < 2^64)
    scalarWalk a base j (⟨base+i,j-i,e⟩ :: acc) fuel

end Boundary
end Oath.X64
