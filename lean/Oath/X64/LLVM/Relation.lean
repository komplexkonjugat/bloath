import Oath.X64.LLVM.Bytes
import Oath.X64.LLVM.Progress
import Oath.X64.NumericFlow

namespace Oath.X64.LLVM.Arch
open Oath.X64.LLVM.Target (File Value Image Jump Status)
set_option backward.match.sparseCases false

def FlagsOK (ρ : Inputs) (t : Status) (g : Flags) :=
  ∀ i x, t.predicate i = some x → (g.test i).map Bool.toNat = some (x.eval ρ)

def BankOK (b : World) (f : Nat → Value) (r : Regs) :=
  ∀ i : GP, ∃ x, r.value i = some x ∧ Holds b x.toNat (f i.val)

-- Only the saved fields of a live continuation can be read on recovery.
def Saved (b : World) (c : Option Continuation) (j : Option Jump) :=
  ∀ q, j = some q → ∃ k, c = some k ∧ k.pc = q.pc ∧ k.buffer = ptr b.sp q.buffer ∧
    0 < k.buffer ∧ q.regs = Target.preserve q.regs ∧
    BankOK b (fun n => if n == 4 then .stack q.sp else q.regs n) k.saved

structure Rel (b : World) (c : Option Continuation) (n : Nat) (f : File) (m : Machine) : Prop where
  layout : Layout b
  pc : m.core.pc = f.pc
  gp : BankOK b f.gp m.core.regs
  vec : ∀ i : GP, Holds b (m.vec i).low.val (f.xmm i.val)
  flags : FlagsOK b.arg f.flags m.core.flags
  mx : MXCSR.valid m.mxcsr = true
  mem : Memory b f.cells m.core.mem
  jump : Saved b c f.jump
  serial : f.serial = n

theorem full {r : Regs} (h : r.value i = some x) : r.read i = some x.toNat := by
  rw [Regs.read,h,Option.map_some,ite_eq_right Bool.false_ne_true,Nat.div_one,Nat.mod_eq_of_lt x.toNat_lt]

theorem ptr_lt (p i) : ptr p i < 2^64 := by
  rw [ptr,wrapped]; exact BIR.Generic.Integer.encode_range ..

theorem ptr_add (p i j) : Word.wrap 64 (↑(ptr p i)+j) = ptr p (i+j) := by
  rw [ptr,ptr,Word.wrap,Word.wrap,Word.wrap,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.emod_add_emod,Int.add_assoc]

theorem ptr_zero (p : Nat) (lt : p < 2^64) : ptr p 0 = p := by
  rw [ptr,Word.wrap,Int.add_zero,Int.emod_eq_of_lt (Int.natCast_nonneg _)
    (show (p : Int) < 2^64 from Int.ofNat_lt.mpr lt)]
  exact Int.toNat_natCast _

theorem narrow {b : World} (geo : Layout b) (data : Holds b x v) (small : x < 2^64)
    (hit : v.narrow w = some y) : Holds b (x%2^w) y := by
  -- Reduce concrete constructors directly. Asking for all equations of
  -- an imported match also generates a private sparse splitter in Lean 4.37.
  have same (eq : w = 64) : x%2^w = x := by rw [eq,Nat.mod_eq_of_lt small]
  have mid (eq : w = 32 ∨ w = 64) (lt : x < 2^32) : x%2^w = x := by
    rcases eq with rfl|rfl
    · exact Nat.mod_eq_of_lt lt
    · exact Nat.mod_eq_of_lt small
  cases v with
  | word a =>
    cases hit
    exact (congrArg (· % 2^w) (show x = a.eval b.arg from data)).trans (Expr.lower _).symm
  | input a k =>
    unfold Value.narrow at hit
    dsimp only at hit
    split at hit
    · next le =>
      cases hit
      change x%2^w = _
      rw [Expr.lower,← show x%2^k = a.eval b.arg from data,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]
    · contradiction
  | upper | depth | stale =>
    unfold Value.narrow at hit
    dsimp only at hit
    split at hit <;> try contradiction
    all_goals
      rename_i width
      cases hit
      rw [mid width]
      · exact data
    first
    | exact (show x = b.upper from data).symm ▸ geo.high
    | exact (show x = b.depth from data).symm ▸ geo.low
    | exact data.1.symm ▸ Nat.lt_of_le_of_lt geo.wire (by decide)
  | _ =>
    unfold Value.narrow at hit
    simp only [Nat.beq_eq_true_eq] at hit
    split at hit <;> try contradiction
    all_goals
      rename_i eq
      cases hit
      rw [same eq]
      exact data

variable {b : World} {c : Option Continuation} {n : Nat} {f : File} {m : Machine}

theorem Rel.atPC (rel : Rel b c n f m) (p : Nat) :
    Rel b c n {f with pc := p} {m with core := {m.core with pc := p}} :=
  {rel with pc := rfl}

theorem Rel.withFlags {tag : Status} (rel : Rel b c n f m) (ok : FlagsOK b.arg tag g) :
    Rel b c n {f with flags := tag} {m with core := {m.core with flags := g}} :=
  {rel with flags := ok}

theorem Rel.reg (rel : Rel b c n f m) (i : GP) :
    ∃ x, m.core.regs.read i = some x ∧ Holds b x (f.gp i.val) ∧ x < 2^64 := by
  obtain ⟨x,hit,den⟩ := rel.gp i
  exact ⟨_,full hit,den,x.toNat_lt⟩

theorem Rel.sp (rel : Rel b c n f m) :
    m.core.regs.read GP.rsp = some (ptr b.sp f.sp) := by
  obtain ⟨x,hit,h,_⟩ := rel.reg GP.rsp
  exact hit.trans (congrArg some h)

theorem Rel.pointer (rel : Rel b c n f m) (hit : f.pointer a = some v) :
    ∃ x, m.core.address a = .ok x ∧ Holds b x v ∧ x < 2^64 := by
  obtain ⟨_,idx,h⟩ := Option.bind_eq_some_iff.mp hit
  have no : a.index = none := by
    simp only [guard] at idx
    split at idx <;> try contradiction
    exact Option.isNone_iff_eq_none.mp (by assumption)
  by_cases rip : a.rip = true
  · rw [ite_eq_left rip] at h
    cases h
    refine ⟨_,?_,rfl,ptr_lt ..⟩
    simp only [State.address,rip,ite_true,no,State.component,bind,pure,Except.bind,Except.pure,
      Int.natCast_zero,Int.zero_mul,Int.add_zero,rel.pc]
  · rw [ite_eq_right rip] at h
    obtain ⟨i,id,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,bound,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard] at bound
    split at bound <;> try contradiction
    rename_i lt
    obtain ⟨x,read,val,_⟩ := rel.reg ⟨i,lt⟩
    have addr : m.core.address a = .ok (Word.wrap 64 (x+a.offset)) := by
      simp only [State.address,ite_eq_right rip,id,no,State.component,State.index,lt,dite_true,
        State.gp,read,need,bind,pure,Except.bind,Except.pure,Int.natCast_zero,Int.zero_mul,Int.add_zero]
    change Holds b x (f.gp i) at val
    cases atReg : f.gp i <;> rw [atReg] at h <;> try contradiction
    all_goals
      rename_i offset
      rw [atReg] at val
      cases h
      refine ⟨_,addr,?_,ptr_lt ..⟩
      first
      | rw [show x = ptr b.sp offset from val,ptr_add]; rfl
      | rw [show x = ptr b.tls offset from val,ptr_add]; rfl

theorem slot_addr (data : Holds b x v) (hit : File.slot v = some i) : x = b.addr i := by
  cases v <;> try contradiction
  all_goals
    unfold File.slot at hit
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i sign
    cases hit
    rw [World.addr]
    first | rw [ite_eq_left sign]; exact data
          | rw [ite_eq_right (Int.not_lt_of_ge (Int.le_of_lt sign))]; exact data

theorem Rel.load (rel : Rel b c n f m) (ptrOK : Holds b p v) (hit : f.load v w = some d) :
    ∃ x, m.core.load p w = .ok x ∧ Holds b x d ∧ x < 2^w := by
  obtain ⟨i,slot,read⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ok,den,small⟩ := rel.mem.lookup read
  exact ⟨_,by rw [State.load,slot_addr ptrOK slot,ok]; rfl,den,small⟩

theorem Rel.read (rel : Rel b c n f m) (hit : f.read w a = some v)
    (nonvec : ∀ i k, a ≠ .vec i k) :
    ∃ x, m.core.source w a = .ok x ∧ Holds b x v ∧ x < 2^(match a with
      | .imm .. => w | _ => a.width) := by
  cases a with
  | imm raw k =>
    cases hit
    exact ⟨_,rfl,rfl,by rw [Word.sext,wrapped]; exact BIR.Generic.Integer.encode_range ..⟩
  | vec => exact False.elim (nonvec _ _ rfl)
  | rel => contradiction
  | mem a k =>
    obtain ⟨_,pointer,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,addr,val,_⟩ := rel.pointer pointer
    obtain ⟨_,load,ok,small⟩ := rel.load val h
    refine ⟨_,?_,ok,small⟩
    unfold State.source
    dsimp only
    unfold State.read
    simp only [addr,bind,Except.bind,load]
  | reg i k high =>
    cases high
    · unfold File.read at hit
      dsimp only at hit
      unfold File.narrow at hit
      simp only [guard] at hit
      split at hit <;> try contradiction
      rename_i size
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨x,read,den⟩ := rel.gp ⟨i,size.1⟩
      refine ⟨_,?_,narrow rel.layout den x.toNat_lt ok,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      unfold State.source
      dsimp only
      unfold State.read
      simp only [State.index,dite_eq_left size.1,State.gp,Regs.read,read,
        Option.map_some,ite_false,Bool.false_eq_true,Nat.div_one,need,bind,Except.bind]
    · unfold File.read at hit
      dsimp only at hit
      obtain ⟨_,bound,ok⟩ := Option.bind_eq_some_iff.mp hit
      simp only [guard] at bound
      split at bound <;> try contradiction
      rename_i size
      obtain ⟨lt,rfl⟩ := size
      cases h : f.gp i <;> rw [h] at ok <;> try contradiction
      rename_i x
      cases ok
      obtain ⟨u,read,den⟩ := rel.gp ⟨i,lt⟩
      change Holds b u.toNat (f.gp i) at den
      rw [h] at den
      refine ⟨u.toNat/256%2^8,?_,?_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      · unfold State.source
        dsimp only
        unfold State.read
        simp only [State.index,dite_eq_left lt,State.gp,Regs.read,read,
          Option.map_some,ite_true,need,bind,Except.bind]
      · change _ = _
        rw [Expr.lower,Expr.binary_eval,Op.run,Expr.eval,show u.toNat = x.eval b.arg from den]

end Oath.X64.LLVM.Arch
