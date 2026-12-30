import Oath.Wasm.LLVM.Loops.Cut

/- A certificate is checked twice at a rotated loop: at the peeled
   entry, then at every possible cyclic binding order. A failure to find
   a cycle, an omitted exit or a mismatched live value refuses the proof. -/
namespace Oath.Wasm.LLVM.Loops
open BIR.Generic (Config Datum sliceWord)
open Structural.Linear (Patch Cells)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

structure Book where
  initial : Ports
  entries : List Case
  invariant : Ports
  iterations : List Case

def Book.accept (b : Book) (k : Graph) (q : Point) :=
  verify k q b.initial b.entries &&
    k.points.all fun h => verify k h b.invariant b.iterations

structure Book.Checked (b : Book) (k : Graph) (q : Point) : Prop where
  start : Covers k q b.initial b.entries
  cycle : ∀ h ∈ k.points, Covers k h b.invariant b.iterations

theorem Book.validated {b k q} (h : Book.accept b k q) : b.Checked k q :=
  ⟨verified (Bool.and_eq_true_iff.mp h).1,fun _ mem =>
    verified (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem)⟩

structure Area where
  base : Nat
  size : Nat
  -- The trapped stack pointer can lie below the first writable byte.
  stack : Option (Nat × Nat)
  deriving DecidableEq

def Area.onTrap (a : Area) (globals : List Value) :=
  match a.stack with
  | none => globals
  | some (i,sp) => globals.set i (word .i32 sp)

def clean : Area := ⟨0,0,none⟩

def Goal (spec : Spec) (m : BIR.Mode) (old : Memory) (globals : List Value) (a : Area) : Rel :=
  fun t b => ∃ (s : BIR.Generic.State) (exit : BIR.Generic.Exit) (u : Memory),
    s.id = spec.id ∧ b = (.stop s exit,{memory := BIR.Generic.Memory.empty.unwind,mode := m}) ∧
    t.store.memory = some u ∧
    ((∃ z, exit = .returned (.word z) ∧ z < 2^32 ∧ t.control = .returned [word .i32 z] ∧
      t.store.poisoned = false ∧ t.store.globals = globals ∧ Patch old u a.base a.size) ∨
    ∃ kind o, let recd := spec.record kind o
      exit = (if kind = 4 ∧ m = .contract then .denied else .trap kind o) ∧
      kind < 9 ∧ 0 < spec.physical ∧ t.store.poisoned = true ∧ t.control = .trapped .unreachable ∧
      t.store.stores = retiredLog spec.base recd ∧ u.record spec.base = some recd.words ∧
      u.load (spec.base+16) 4 = some 2 ∧
      t.store.globals = a.onTrap globals ∧ Patch old u spec.base 20)

structure Setup where
  k : Graph
  entry : Point
  input : Data
  mode : BIR.Mode
  area : Area
  inv : Data → Prop

namespace Setup
def goal (u : Setup) := Goal u.k.spec u.mode u.input.mem u.k.p.inst.globals u.area
def cut (u : Setup) : Rel := fun t i =>
  u.input.meet u.k u.entry u.mode t i ∨ (∃ h ∈ u.k.points, ∃ d, u.inv d ∧ d.meet u.k h u.mode t i) ∨
    (t.stopped ∧ u.goal t i)

theorem next {u : Setup} {a r s i} (inv : u.inv (Ports.eval a r))
    (h : (End.next a).post u.k r u.mode s i) : u.cut s i := by
  obtain ⟨q,mem,hit⟩ := h
  exact .inr (.inl ⟨q,mem,_,inv,hit⟩)

theorem ret {u : Setup} {r : Model} {v x t i}
    (patch : Patch u.input.mem (r.mem v) u.area.base u.area.size)
    (h : (End.ret x v).post u.k r u.mode t i) : u.cut t i := by
  obtain ⟨⟨s,owner,exit⟩,out,healthy,globals,mem,small⟩ := h
  exact .inr (.inr ⟨by rw [State.stopped,out],
    s,_,_,owner,exit,mem,.inl ⟨_,rfl,small,out,healthy,globals,patch⟩⟩)

theorem fault {u : Setup} {r : Model} {v kind o t i}
    (patch : Patch u.input.mem (r.mem v) u.k.spec.base 20)
    (words : (r.mem v).record u.k.spec.base = some (u.k.spec.record kind o).words)
    (flag : (r.mem v).load (u.k.spec.base+16) 4 = some 2)
    (h : (End.fault kind o v (u.area.onTrap u.k.p.inst.globals)).post u.k r u.mode t i) : u.cut t i := by
  obtain ⟨⟨s,owner,exit⟩,out,bad,writes,mem,reg,small,pos⟩ := h
  exact .inr (.inr ⟨by rw [State.stopped,out],
    s,_,_,owner,exit,mem,.inr ⟨kind,o,rfl,small,pos,bad,out,writes,words,flag,reg,patch⟩⟩)

def Certified (k : Graph) (q : Point) (d : Data) (m : BIR.Mode) (a : Area) :=
  ∃ link : Simulation k.spec.code (Goal k.spec m d.mem k.p.inst.globals a),
    ∀ {s i}, d.meet k q m s i → link.cut s i

theorem certify (u : Setup)
    (start : Runs u.k u.entry u.input u.mode u.cut)
    (body : ∀ h ∈ u.k.points, ∀ d, u.inv d → Runs u.k h d u.mode u.cut) :
    Certified u.k u.entry u.input u.mode u.area := by
  refine ⟨⟨u.k.p.limit,u.cut,?_⟩,fun h => .inl h⟩
  rintro s i (init|⟨h,mem,d,inv,live⟩|done)
  · exact .inr (start init)
  · exact .inr (body h mem d inv live)
  · exact .inl done
end Setup

def Fits (p : Image) (mem : Memory) := mem.pages = p.mem.pages ∧ mem.limit = p.mem.limit

structure Slice (mem : Memory) (base : Nat) (xs : List Nat) : Prop where
  null : xs.length = 0 ∨ base ≠ 0
  cap : xs.length ≤ 536870911
  stop : base + 4*xs.length < 2^32
  cells : Cells mem base .full xs.length (sliceWord xs)

namespace Slice
variable {mem base xs} (h : Slice mem base xs)

include h in
theorem length : xs.length < 2^32 := Nat.lt_of_le_of_lt h.cap (by decide)

include h in
theorem address : base < 2^32 := Nat.lt_of_le_of_lt (Nat.le_add_right ..) h.stop

include h in
theorem access {i : Nat} (lt : i < xs.length) :
    base+i*4 < 2^32 ∧ mem.load (base+i*4) 4 = some (sliceWord xs i) ∧ sliceWord xs i < 2^32 := by
  rw [Nat.mul_comm]
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_of_lt lt)) _) h.stop,
    h.cells i lt⟩
end Slice

-- A small set of variable names shared by all visits. i32 arithmetic
-- still uses E.make, including LLVM's modulo and constant folding.
def var32 (i : Nat) := E.param 32 i
def add (x y : E) := E.make (.add 32) x y
def times (x : E) (n : Nat) := E.make (.mul 32) x (.num n)
def lt (x y : E) := E.make .lt x y
def eq (x y : E) := E.make .eq x y
def inc (x : E) := add x (.num 1)
def offset (base i : E) := add base (times i 4)
def widenEnd (base n : E) := E.make (.add 64) (E.make (.mul 64) n (.num 4)) base
def u32 : BIR.Generic.Integer := ⟨32,false⟩
def model (mem : Memory) (xs : List Nat) (args : Nat → Nat) (rest : Nat → Nat) : Model :=
  ⟨⟨args,rest⟩,xs,fun _ _ => 0,fun _ => mem⟩

theorem checkedAdd {a b : Nat} (ok : a+b < 2^32) :
    BIR.Generic.calculate u32 .add a b = .ok (a+b) := by
  simp only [BIR.Generic.calculate,u32,BIR.Generic.Integer.value,Bool.false_and,
    Bool.false_eq_true,ite_false,BIR.Generic.Integer.fits,← Int.natCast_add,Int.natCast_nonneg,
    true_and,Int.ofNat_lt,BIR.Generic.Integer.encode_nat,BIR.Generic.Integer.modulus,
    decide_eq_true ok,ite_true,Nat.mod_eq_of_lt ok]

theorem test_lt (a b : Nat) : taken (decide (a < b)).toNat = decide (a < b) := by
  cases decide (a < b) <;> rfl

theorem test_eq (a b : Nat) : taken (decide (a = b)).toNat = decide (a = b) := by
  cases decide (a = b) <;> rfl

theorem scaled {a n cap : Nat} (h : a+n*4 < 2^cap) :
    (a+n*4%2^cap)%2^cap = a+n*4 := by
  rw [Nat.add_mod_mod,Nat.mod_eq_of_lt h]

def viewGuard (base n : E) (nz active : Bool) : Laws :=
  [.size n,.test (lt (.num 536870911) n) false,
   .test (eqz (lt (widenEnd base n) (.num (2^32)))) false,
   .test base nz,.test (eqz n) (!active)] ++ (if nz then [] else [.test n false] : Laws)

theorem empty (r : Model) : Valid [] r := fun _ h => nomatch h

theorem eqz_taken (a : Nat) : taken (decide (a = 0)).toNat = !taken a := by
  by_cases z : a = 0
  · rw [z]; rfl
  · rw [decide_eq_false z,show taken a = true from decide_eq_true z]; rfl

theorem viewGuard_valid {r : Model} {base n : E} (h : Slice (r.mem 0) (base.eval r.env) r.slice)
    (len : n.eval r.env = r.slice.length) :
    Valid (viewGuard base n (taken (base.eval r.env)) (taken r.slice.length)) r := by
  have size : r.slice.length < 2^64 := Nat.lt_trans h.length (by decide)
  have end64 : (widenEnd base n).eval r.env = base.eval r.env + 4*r.slice.length := by
    simp only [widenEnd,E.make_eval,E.eval,Op.eval,len,Nat.mod_add_mod]
    rw [Nat.add_comm,Nat.mul_comm,Nat.mod_eq_of_lt (Nat.lt_trans h.stop (by decide))]
  rw [viewGuard,append]
  constructor
  · refine cons.mpr ⟨⟨len.symm,size⟩,cons.mpr ⟨?_,cons.mpr ⟨?_,cons.mpr ⟨rfl,
      cons.mpr ⟨?_,empty _⟩⟩⟩⟩⟩
    · rw [Law.holds,lt,E.make_eval,Op.eval,E.eval,len,decide_eq_false (Nat.not_lt_of_ge h.cap)]
      rfl
    · rw [Law.holds,eqz,E.make_eval,lt,E.make_eval,end64,E.eval,E.eval,Op.eval,Op.eval,
        decide_eq_true h.stop]
      rfl
    · rw [Law.holds,eqz,E.make_eval,E.eval,Op.eval,len,eqz_taken]
  · by_cases z : base.eval r.env = 0
    · rw [z]
      have zero := h.null.resolve_right (fun ne => ne z)
      exact cons.mpr ⟨by rw [Law.holds,len,zero]; rfl,empty _⟩
    · rw [taken,decide_eq_true z]; exact empty _

theorem bits_swap {f : Bool → Bool → Bool} (symm : ∀ a b, f a b = f b a) (w a b : Nat) :
    BIR.Generic.bits f w b a = BIR.Generic.bits f w a b := by
  apply bits_ext _ _ _ _ (BIR.Generic.bits_range ..)
  intro i hi
  rw [BIR.Generic.bits_digit,decide_eq_true hi,Bool.true_and,symm]

theorem addOne {a : Nat} (h : a+1 < 2^32) (x : E) (r : Model) (e : x.eval r.env = a) :
    (inc x).eval r.env = a+1 := by
  rw [inc,add,E.make_eval,Op.eval,e,E.eval,Nat.mod_eq_of_lt h]

theorem plusStep {a : Nat} (x y : E) (r : Model) (h : x.eval r.env + y.eval r.env < 2^32)
    (e : a = x.eval r.env + y.eval r.env) : (add x y).eval r.env = a := by
  rw [add,E.make_eval,Op.eval,Nat.mod_eq_of_lt h,e]

theorem testYes {r : Model} {x y : E} (h : x.eval r.env < y.eval r.env) :
    (Law.test (lt x y) true).holds r := by
  rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,decide_eq_true h]

theorem testNo {r : Model} {x y : E} (h : ¬x.eval r.env < y.eval r.env) :
    (Law.test (lt x y) false).holds r := by
  rw [Law.holds,lt,E.make_eval,Op.eval,test_lt,decide_eq_false h]

theorem testInv {r : Model} {x : E} {b : Bool} (h : (Law.test x b).holds r) :
    (Law.test (eqz x) (!b)).holds r := by
  rw [Law.holds,eqz,E.make_eval,Op.eval,E.eval,eqz_taken,h]

theorem indexAddress {r : Model} {x i : E} {base j : Nat}
    (a : x.eval r.env = base) (b : i.eval r.env = j) (small : base+j*4 < 2^32) :
    (offset x i).eval r.env = base+j*4 := by
  simp only [offset,add,times,E.make_eval,Op.eval,a,b,E.eval,scaled small]

theorem startView {p : Image} {mem : Memory} {base xs} {n : E} {r : Model}
    (fits : Fits p mem) (view : Slice mem base xs) (emptyMem : ∀ j, r.mem j = mem)
    (data : r.slice = xs) (addr : (var32 0).eval r.env = base) (size : n.eval r.env = xs.length) :
    p.live r ∧ Valid (viewGuard (var32 0) n (taken base) (taken xs.length)) r := by
  refine ⟨fun j => by rw [emptyMem]; exact fits,?_⟩
  have h : Slice (r.mem 0) ((var32 0).eval r.env) r.slice := by rw [emptyMem,addr,data]; exact view
  have ok := viewGuard_valid h (n := n) (size.trans (congrArg List.length data.symm))
  rw [addr,data] at ok; exact ok

end Oath.Wasm.LLVM.Loops
