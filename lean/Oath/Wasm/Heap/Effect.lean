import Oath.Wasm.Heap.Lower

namespace Oath.Wasm.Structural.Heap
open Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Values Datum World Instruction execute finish Check operand owner bufferView)
set_option backward.match.sparseCases false

def resumeAt (s : BIR.Generic.State) (jump : Option Nat) (v : Values) : BIR.Generic.State :=
  ⟨s.id,⟨jump.getD s.frame.block,if jump.isSome then 0 else s.frame.pc+1,v⟩,s.saved⟩

def arena := heapStop-literals

-- A command accounts for a single source instruction. The service case
-- establishes its postcondition for every valid nonzero grant, including
-- the copy effect of an arbitrary moving reallocation.
inductive Effect (p : Program) (c : Site) (r : Ram) (ls : Locals)
    (s : BIR.Generic.State) (w : World) (row : Instruction) : Line → Prop where
  | next {jump body v d mem locals} :
      execute p.code w.mode s w.memory row = .tick (.run (resumeAt s jump v)) w.memory →
      Flow c r ls [] body {r with mem} locals [] →
      Patch r.mem mem literals arena →
      Live d c locals mem v →
      Effect p c r ls s w row ⟨.next body,some d,jump⟩
  | call {args body v d} (q : Request) :
      execute p.code w.mode s w.memory row = .tick (.run (resumeAt s none v)) w.memory →
      q.valid → Flow c r ls [] args r ls q.args →
      (∀ a m, q.grant a → Changed q a r.mem m → Patch r.mem m heapStart heapBytes →
        ∃ mem locals, Flow c {r with mem := m} ls [raw a] body {r with mem} locals [] ∧
          Patch m mem heapStart heapBytes ∧ Live d c locals mem v) →
      Effect p c r ls s w row (Heap.call d args q.op body)
  | pass {test body d} :
      Flow c r ls [] test r ls [flag 0] → Effect p c r ls s w row (line d body) →
      Effect p c r ls s w row ⟨.test test body,some d,none⟩
  | trap {test body d} :
      execute p.code w.mode s w.memory row = finish s w.memory (.trap 3 row.origin) →
      Flow c r ls [] test r ls [flag 1] →
      Effect p c r ls s w row ⟨.test test body,some d,none⟩
  | ret {body n} :
      execute p.code w.mode s w.memory row = finish s w.memory (.returned (.word n)) →
      Flow c r ls [] body r ls [raw n] → n < 2^64 →
      Effect p c r ls s w row ⟨.ret body,none,none⟩

structure Row (p : Program) (c : Site) (r : Ram) (ls : Locals) (s : BIR.Generic.State)
    (w : World) (row : Instruction) (d : Map) : Prop where
  live : Live d c ls r.mem s.frame.get
  room : heapStop ≤ r.mem.size
  ty : c.ty d.top = some .i64
  ty' : c.ty (d.top+1) = some .i64
  ok : Defined p s w row
  root : s.saved = []

variable {p : Program} {d : Map} {c : Site} {ls : Locals} {r : Ram} {s : BIR.Generic.State}
  {w : World} {row : Instruction} {x : Atom} {v : Vec} {a : Nat → Datum}
  {i z b n k slot dst : Nat} {xs : Bytes}

theorem Map.number (hit : d.num i = some x) : d.get (.reg i) = some (.num x) := by
  obtain ⟨t,h,e⟩ := Option.bind_eq_some_iff.mp hit
  cases t <;> cases e; exact h

theorem Map.vector (hit : d.vec i = some v) : d.get (.slot i) = some (.vec v) := by
  obtain ⟨t,h,e⟩ := Option.bind_eq_some_iff.mp hit
  cases t <;> cases e; exact h

theorem Map.string (hit : d.str i = some (b,xs)) : d.get (.reg i) = some (.str b xs) := by
  obtain ⟨t,h,e⟩ := Option.bind_eq_some_iff.mp hit
  cases t <;> cases e; exact h

theorem Row.num (h : Row p c r ls s w row d) (hit : d.num i = some x) :
    ∃ z, BIR.Generic.word s i = some z ∧ Known c ls d.top x z := by
  obtain ⟨z,eq,ok⟩ := h.live.num (Map.number hit)
  exact ⟨z,by rw [BIR.Generic.word,eq]; rfl,ok⟩

theorem Row.index (h : Row p c r ls s w row d) (hit : d.num i = some x) :
    ∃ z, operand s 64 i = some z ∧ Known c ls d.top x z := by
  obtain ⟨z,eq,ok⟩ := h.num hit
  exact ⟨z,BIR.Generic.operand_iff.mpr ⟨eq,ok.1⟩,ok⟩

theorem Row.byte (h : Row p c r ls s w row d) (hit : d.num i = some x)
    (miss : operand s 8 i = none → execute p.code w.mode s w.memory row = finish s w.memory .unsupported) :
    ∃ z, operand s 8 i = some z ∧ Known c ls d.top x z ∧ z < 256 := by
  obtain ⟨z,eq,ok⟩ := h.num hit
  by_cases lt : z < 2^8
  · exact ⟨z,BIR.Generic.operand_iff.mpr ⟨eq,lt⟩,ok,lt⟩
  · exact False.elim (h.ok.supported (miss (by simp [operand,eq,guard,lt])))

theorem Row.lit (h : Row p c r ls s w row d) (hit : d.lit i = some z) :
    BIR.Generic.word s i = some z := by
  obtain ⟨t,get,e⟩ := Option.bind_eq_some_iff.mp hit
  cases t <;> cases e
  obtain ⟨n,eq,known⟩ := h.num get
  exact eq.trans (congrArg some known.2)

theorem Row.write (h : Row p c r ls s w row d) (val : Known c ls d.top x z)
    (run : execute p.code w.mode s w.memory row = .tick (.run (BIR.Generic.write s dst z)) w.memory) :
    Effect p c r ls s w row (line (d.result dst x)) :=
  .next run .nil (.refl ..) (h.live.write val (.reg dst))

theorem Buffer.owner (h : Buffer c ls r.mem d.top v b n k a)
    (get : s.frame.get (.slot slot) = some (.buffer (.word 8) n a)) :
    BIR.Generic.owner s slot 8 = some (n,a) := by simp [BIR.Generic.owner,get,guard,h.len.1]

theorem Buffer.view (h : Buffer c ls r.mem d.top v b n k a)
    (get : s.frame.get (.slot slot) = some (.buffer (.word 8) n a)) (mem : BIR.Generic.Memory) :
    bufferView s mem slot (.word 8) false =
      some ⟨n,a,fun i z => (s.write (.slot slot) (.buffer (.word 8) n (BIR.Generic.putWord a i z)),mem)⟩ := by
  simp [bufferView,get,guard,h.len.1]

theorem Region.bounded (h : Region b k) (room : heapStop ≤ n) :
    b+k ≤ n := Nat.le_trans h.2.2 room

theorem Patch.room {m u : Memory} {base size : Nat} (h : Patch m u base size)
    (space : heapStop ≤ m.size) : heapStop ≤ u.size := by
  unfold Memory.size; rw [h.pages]; exact space

end Oath.Wasm.Structural.Heap
