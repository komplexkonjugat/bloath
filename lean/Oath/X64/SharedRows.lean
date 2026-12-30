import Oath.X64.SharedValidate

/- Source-to-address correspondence for every row of every selected
   frame. In particular, no absent lowering can silently drop a row.
   The proof works also for unreachable blocks and recursive calls. -/
namespace Oath.X64.Structural.DSO
open Oath.BIR.Generic
set_option backward.match.sparseCases false
variable {p : Plan} {m : V31.Module} {t : Numeric.Binary}

def Rows (m : V31.Module) (p : Plan) (t : Numeric.Binary) :=
  ∀ k i, (k,i) ∈ (selected m).image.code →
    ∃ l pc body, p.base.find k.definition = some l ∧ p.row l k i.action = some body ∧
      address t.listing.symbols (.site k) = some pc ∧ t.Encodes pc body

theorem rows (c : Compiled m p t) : Rows m p t := by
  intro k i mem
  rw [← c.source] at mem
  have lowered := List.all_eq_true.mp (Bool.and_eq_true_iff.mp c.support).2 _ mem
  obtain ⟨xs,eq⟩ := Option.isSome_iff_exists.mp lowered
  have member : xs ∈ p.program.code.filterMap p.labelled :=
    List.mem_filterMap.mpr ⟨_,mem,eq⟩
  obtain ⟨l,fn,eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨body,row,eq⟩ := Option.bind_eq_some_iff.mp eq
  cases eq
  obtain ⟨before,_,split⟩ := List.mem_iff_append.mp member
  have all := c.encoding.symbols
  simp only [Plan.asm,split,List.flatten_append,List.flatten_cons,List.append_assoc,List.cons_append] at all
  rw [← List.append_assoc _ before.flatten] at all
  obtain ⟨pc,key,fragment⟩ := all.slice
  exact ⟨l,pc,body,fn,row,key,fragment⟩

theorem proved (c : Compiled m p t) (mem : (k,i) ∈ (selected m).image.code)
    (act : i.action = .guard op .proved) :
    ∃ pc ops, address t.listing.symbols (.site k) = some pc ∧ Storage.noBranch ops = true ∧
      t.Encodes pc (ops ++ [jump (.site {k with pc := k.pc+1})]) := by
  obtain ⟨l,pc,body,_,row,addr,enc⟩ := rows c _ _ mem
  rw [act] at row
  have kept : ∃ ops, Storage.noBranch ops = true ∧
      body = ops ++ [jump (.site {k with pc := k.pc+1})] := by
    cases p with
    | storage s => exact Storage.proved_row (p := s) row
    | heap s => exact Heap.proved_row (imports := imports) (p := s) row
    | numeric s => exact Storage.proved_row (p := s.toPlan) row
  obtain ⟨ops,no,rfl⟩ := kept
  exact ⟨pc,ops,addr,no,enc⟩

theorem requires_row (c : Compiled m p t) (mem : (k,i) ∈ (selected m).image.code)
    (act : i.action = .trap 4) :
    ∃ l pc, p.base.find k.definition = some l ∧ address t.listing.symbols (.site k) = some pc ∧
      t.Encodes pc [mov 0 0,mov 2 5,jump (.leave l.fn.id)] := by
  obtain ⟨l,pc,body,find,row,addr,enc⟩ := rows c _ _ mem
  rw [act] at row
  have eq : body = raise l.fn.id 4 := by
    cases p <;> exact (Option.some.inj row).symm
  rw [eq] at enc
  exact ⟨l,pc,find,addr,enc⟩

-- This statement is independent of the operand values, including all
-- four neutral arithmetic cases. Both source registers must be read.
theorem arithmetic {tag : Nat} (c : Compiled m p t) (mem : (k,i) ∈ (selected m).image.code)
    (act : i.action = .fp dst (.binary f tag x y)) (range : 16 ≤ tag ∧ tag ≤ 19) :
    ∃ pc a b d, address t.listing.symbols (.site k) = some pc ∧
      t.Encodes pc [Numeric.xmm f 0 a,Numeric.xmm f 1 b,Numeric.alu f tag,
        Numeric.moveBits f.width 0 0 false,save 0 d,jump (.site {k with pc := k.pc+1})] := by
  obtain ⟨l,pc,body,_,row,addr,enc⟩ := rows c _ _ mem
  rw [act] at row
  cases p with
  | storage | heap => contradiction
  | numeric s =>
    change (do return (← Numeric.scalarOp l k dst (.binary f tag x y)) ++
      [jump (.site {k with pc := k.pc+1})] : Option Asm) = some body at row
    obtain ⟨ops,code,row⟩ := Option.bind_eq_some_iff.mp row
    cases row
    rw [Numeric.scalarOp] at code
    obtain ⟨d,_,code⟩ := Option.bind_eq_some_iff.mp code
    obtain ⟨_,_,code⟩ := Option.bind_eq_some_iff.mp code
    obtain ⟨a,_,code⟩ := Option.bind_eq_some_iff.mp code
    obtain ⟨b,_,code⟩ := Option.bind_eq_some_iff.mp code
    obtain ⟨_,eq,code⟩ := Option.bind_eq_some_iff.mp code
    cases eq
    cases code
    rw [Numeric.arithmetic_kept range] at enc
    exact ⟨pc,a,b,d,addr,enc⟩

theorem literal_address {d : Nat} (c : Compiled m p t) (mem : (k,i) ∈ (selected m).image.code)
    (act : i.action = .strConst d xs) :
    ∃ pc off delta, address t.listing.symbols (.site k) = some pc ∧
      delta+xs.length ≤ p.pool.length ∧
      t.Encodes pc (literal off delta xs.length ++ [jump (.site {k with pc := k.pc+1})]) := by
  obtain ⟨l,pc,body,_,row,addr,enc⟩ := rows c _ _ mem
  rw [act] at row
  cases p with
  | storage | numeric => contradiction
  | heap s =>
    change (do
      let off ← Heap.text l d
      let delta ← Heap.Pool.find 0 xs s.pool
      guard (BIR.Generic.validText xs && delta+xs.length ≤ s.pool.bytes.length)
      return literal off delta xs.length ++ [jump (.site {k with pc := k.pc+1})] : Option Asm) =
        some body at row
    obtain ⟨off,_,row⟩ := Option.bind_eq_some_iff.mp row
    obtain ⟨delta,_,row⟩ := Option.bind_eq_some_iff.mp row
    simp only [guard] at row
    split at row
    · next valid =>
      cases row
      exact ⟨pc,off,delta,addr,of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2,enc⟩
    · contradiction

-- A sibling may change the validity of the input container. Once both
-- containers link, the selected frames and their metadata suffice.
theorem siblings (left : m.linked = true) (right : other.linked = true)
    (same : selected m = selected other) : emitElf m = emitElf other := by
  have arch := congrArg V31.Module.target same
  have key := congrArg V31.Module.entry same
  have names := congrArg V31.Module.names same
  change m.target = other.target at arch
  change m.entry = other.entry at key
  change m.names = other.names at names
  have fits (q : Plan) : q.fits m = q.fits other := by
    unfold Plan.fits
    rw [same,key,names]
  simp only [emitElf,compile,left,right,arch,plan,fits,same]

end Oath.X64.Structural.DSO
