import Oath.Wasm.Linear.Program
import Oath.Wasm.Linear.Route

/- The ABI accepts i64 words, including both members of a descriptor.
   The prologue checks those full words before any i32.wrap_i64. Only
   the Boolean result of each test is narrowed at the branch. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Values)
set_option backward.match.sparseCases false

def fixed (d : Plan) (l : Layout) (i : Nat) :=
  match d.kind l (.slot i) with
  | .view size => size
  | _ => none

def descriptor (s : Space) (size : Option Nat) : Expr :=
  let base := reg 0
  let n := reg 1
  let stop := Expr.bin 0x7c base (.bin 0x7e (.lit 4) n)
  let cap := Expr.bin 0x54 n (.lit 536870912)
  let fits := Expr.bin 0x54 stop (.lit (2^32))
  let span := Expr.bin 0x83 (.bin 0x5a base (.lit 16)) (.bin 0x5a (.lit s.floor) stop)
  let live := Expr.choose (.bin 0x51 n (.lit 0)) (.lit 1) span
  let static := size.elim (Expr.lit 1) fun k => .bin 0x51 (.lit k) n
  -- Also check the base independently: an out-of-range i64 base can
  -- overflow the sum before the Wasm32 extent comparison.
  let valid := Expr.bin 0x83 (.bin 0x54 base (.lit (2^32)))
    (.bin 0x83 cap (.bin 0x83 fits (.bin 0x83 live static)))
  .bin 0x51 valid (.lit 0)

def pair (x y : Nat) (loc : Loc) := if loc = .reg 0 then x else y
def inputs (x y : Nat) : Values := fun loc => some (.word (pair x y loc))

def gate (s : Space) (d : Plan) (l : Layout) (i : Nat) : Seq :=
  let idx := pair (d.addr l (.slot i)) (d.lengthSlot l i)
  expression idx (descriptor s (fixed d l i)) [] ++ [(.numeric 0xa7,[.i64])]

def tests (s : Space) (d : Plan) (l : Layout) := d.views.map (gate s d l)

def prefixOps : List Seq → List Instr
  | [] => []
  | t::ts => ops t ++ [.branchIf .empty,.unreachable,.finish] ++ prefixOps ts

def prefixOK (c : Site) (rest : List Instr) : List Seq → Bool
  | [] => true
  | t::ts =>
    let after := prefixOps ts ++ rest
    let tail := Instr.unreachable::.finish::after
    ready c (.branchIf .empty::tail) t && c.ready (.branchIf .empty::tail) [.i32] &&
      passes c tail after && prefixOK c rest ts

variable {s : Space} {base n i : Nat} {size : Option Nat} {c : Site}
  {ls : Locals} {r : Ram} {fs : List Frame} {d : Plan} {l : Layout}

-- Both arithmetic operations execute even on an invalid descriptor.
-- Prove that the two independent caps make wraparound irrelevant to
-- the final decision, including for a raw length equal to 2^32.
private def rawCheck (s : Space) (base n : Nat) (size : Option Nat) :=
  let stop := (base+(4*n)%2^64)%2^64
  decide (base < 2^32) && (decide (n < 536870912) && (decide (stop < 2^32) &&
    ((decide (n = 0) || (decide (base ≥ 16) && decide (s.floor ≥ stop))) &&
      size.all (· == n))))

private theorem rawCheck_iff :
    rawCheck s base n size = (mapped s base n && size.all (· == n)) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro test
    simp only [rawCheck,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true] at test
    obtain ⟨lo,cap,stop,live,len⟩ := test
    have bound := Nat.le_of_lt_succ cap
    have wide := Nat.lt_trans (Nat.add_lt_add_of_lt_of_le lo (Nat.mul_le_mul_left 4 bound))
      (by decide : 2^32+4*536870911 < 2^64)
    have mul := Nat.lt_of_le_of_lt (Nat.le_add_left ..) wide
    rw [Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt wide] at stop live
    have nonnull : n = 0 ∨ base ≠ 0 :=
      live.imp_right fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 16) h.1)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true nonnull,decide_eq_true ⟨bound,stop⟩⟩,
        decide_eq_true live⟩,len⟩
  · intro test
    obtain ⟨ok,len⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨_,cap,stop,_⟩ := extent ok
    have lt := Nat.lt_of_le_of_lt (Nat.le_add_right ..) stop
    have wide := widen32 (Nat.le_of_lt stop)
    have mul := Nat.lt_of_le_of_lt (Nat.le_add_left ..) wide
    have live := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    simp only [rawCheck,Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt wide,
      Bool.and_eq_true_iff,decide_eq_true_eq,Bool.or_eq_true]
    exact ⟨lt,Nat.lt_succ_of_le cap,stop,live,len⟩

theorem descriptor_result (addr : base < 2^64) (length : n < 2^64) (floor : s.floor < 2^64)
    (known : size.all (· < 2^64)) :
    Eval (inputs base n) (descriptor s size)
      (if mapped s base n && size.all (· == n) then 0 else 1) := by
  have b : Eval (inputs base n) (reg 0) base := ⟨rfl,addr⟩
  have count : Eval (inputs base n) (reg 1) n := ⟨rfl,length⟩
  have four : Eval (inputs base n) (.lit 4) 4 := Eval.lit (by decide)
  have endAt := b.add (four.op 0x7e count rfl rfl (n := 4*n) rfl)
  have static : Eval (inputs base n) (size.elim (Expr.lit 1) fun k => .bin 0x51 (.lit k) (reg 1))
      (size.all (· == n)).toNat := by
    cases size with
    | none => exact Eval.one
    | some k =>
      have eq : (k == n) = decide (k = n) := by rw [Bool.eq_iff_iff,Nat.beq_eq_true_eq,decide_eq_true_eq]
      change Eval _ _ (k == n).toNat
      rw [eq]; exact (Eval.lit (of_decide_eq_true known)).equal count
  have lo := b.ge (Eval.lit (by decide : 16 < 2^64))
  have hi := (Eval.lit floor).ge endAt
  have live := (count.equal Eval.zero).choose Eval.one (lo.both hi)
  have eq (a b : Bool) : (if a then 1 else b.toNat) = (a || b).toNat := by cases a <;> rfl
  rw [eq] at live
  have fits := endAt.less (Eval.lit (by decide : 2^32 < 2^64))
  have start := b.less (Eval.lit (by decide : 2^32 < 2^64))
  have bound := count.less (Eval.lit (by decide : 536870912 < 2^64))
  have final : Eval (inputs base n) (descriptor s size)
      (decide ((rawCheck s base n size).toNat = 0)).toNat :=
    (start.both (bound.both (fits.both (live.both static)))).equal Eval.zero
  have result (a : Bool) : (decide (a.toNat = 0)).toNat = if a then 0 else 1 := by cases a <;> rfl
  rw [rawCheck_iff,result] at final
  exact final

theorem descriptor_valid (ok : mapped s base n) (floor : s.floor < 2^64)
    (len : size.all (· == n)) :
    Eval (inputs base n) (descriptor s size) 0 := by
  obtain ⟨_,cap,stop,_⟩ := extent ok
  have lt := Nat.lt_of_le_of_lt (Nat.le_add_right ..) stop
  have len64 := Nat.lt_of_le_of_lt cap (by decide : 536870911 < 2^64)
  have known : size.all (· < 2^64) := by
    cases size with
    | none => rfl
    | some k =>
      have eq : k = n := Nat.eq_of_beq_eq_true len
      subst k; exact decide_eq_true len64
  have valid := descriptor_result (widen32 (Nat.le_of_lt lt)) len64 floor known
  rw [ok,len] at valid
  exact valid

def Descriptors (s : Space) (d : Plan) (l : Layout) (c : Site) (ls : Locals) :=
  ∀ i ∈ d.views, ∃ base n, mapped s base n ∧ (fixed d l i).all (· == n) ∧
    Has c ls (d.addr l (.slot i)) base ∧ Has c ls (d.lengthSlot l i) n

theorem gate_valid (ok : Descriptors s d l c ls) (mem : i ∈ d.views) (floor : s.floor < 2^64) :
    Flow c r ls [] (gate s d l i) r ls [flag 0] := by
  obtain ⟨base,n,valid,len,addr,count⟩ := ok i mem
  have live : Reads (pair (d.addr l (.slot i)) (d.lengthSlot l i)) (inputs base n) c ls := by
    intro x z eq
    change some (BIR.Generic.Datum.word (pair base n x)) = some (.word z) at eq
    cases eq
    unfold pair
    split <;> first | exact addr | exact count
  exact Flow.test live _ (descriptor_valid valid floor len).eq

theorem preflight {ts : List Seq} {rest : List Instr}
    (valid : ∀ t ∈ ts, Flow c r ls [] t r ls [flag 0]) (ok : prefixOK c rest ts)
    (env : Context c r ls fs) :
    Leads (r.run c ls fs (prefixOps ts ++ rest) []) (r.run c ls fs rest []) := by
  induction ts with
  | nil => exact fun seg => seg
  | cons t ts ih =>
    rw [prefixOK] at ok
    simp only [Bool.and_eq_true_iff] at ok
    obtain ⟨⟨⟨first,mid⟩,skip⟩,tail⟩ := ok
    obtain ⟨_,_,go⟩ := (valid t (.head _)).run env first mid
    rw [prefixOps,List.append_assoc,List.append_assoc]
    intro u seg
    exact go (pass env mid skip (ih (fun _ h => valid _ (.tail _ h)) tail seg))

end Oath.Wasm.Structural.Linear
