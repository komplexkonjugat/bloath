import Oath.X64.LLVM.Loops.Engine

/- A cut is a simultaneous substitution, including the saved register
   bank and all live spills. Only the heap contents and machine itself
   persist unchanged. Forgetting a register is always permitted. -/
namespace Oath.X64.LLVM.Loops
open Arch
open Oath.X64.LLVM.Target (File Bank Value Jump)
set_option backward.match.sparseCases false

abbrev Sub := Nat → Option Expr

def rename (θ : Sub) : Expr → Expr
  | .arg i w => match θ i with
    | none => .arg i w
    | some a => .cut w a
  | .cut w a => .cut w (rename θ a)
  | .bin k w a b => .bin k w (rename θ a) (rename θ b)
  | .put k h a b => .put k h (rename θ a) (rename θ b)
  | .fp f k i a b => .fp f k i (rename θ a) (rename θ b)
  | .lit n => .lit n

def substitute (θ : Sub) (x : Expr) := norm (rename θ x)

def instantiate (θ : Sub) (ρ : Inputs) : Inputs :=
  {ρ with word := fun i => match θ i with | none => ρ.word i | some x => x.eval ρ}

theorem substitute_ok (θ : Sub) (ρ : Inputs) (x : Expr) :
    (substitute θ x).eval ρ = x.eval (instantiate θ ρ) := by
  rw [substitute,norm_eval]
  induction x with
  | lit => rfl
  | arg i w => simp only [rename,Expr.eval,instantiate]; cases θ i <;> rfl
  | cut _ _ ih => rw [rename,Expr.eval,Expr.eval,ih]
  | put _ _ _ _ ih jh | bin _ _ _ _ ih jh | fp _ _ _ _ _ ih jh =>
    rw [rename,Expr.eval,Expr.eval,ih,jh] <;> rfl

def Fact.sub (θ : Sub) : Fact → Fact
  | .test x v => .test (substitute θ x) v
  | .eq x y v => .eq (substitute θ x) (substitute θ y) v
  | .lt x y => .lt (substitute θ x) (substitute θ y)
  | .le x y => .le (substitute θ x) (substitute θ y)
  | .extent x y => .extent (substitute θ x) (substitute θ y)

def establishes (fs : Facts) (θ : Sub) (gs : Facts) :=
  gs.all fun g => match solve fs (g.sub θ) with | .yes _ => true | .no => false

theorem established (env : TrueAt fs ρ) (ok : establishes fs θ gs) :
    TrueAt gs (instantiate θ ρ) := by
  intro g mem
  have hit := List.all_eq_true.mp ok _ mem
  split at hit <;> try contradiction
  rename_i h _
  have known := h ρ env
  cases g <;> simp only [Fact.sub,Fact.trueAt,substitute_ok] at known <;> exact known

def Area.sub (θ : Sub) : Area → Area
  | .slice p n => .slice (substitute θ p) (substitute θ n)
  | a => a

def agrees (θ : Sub) (s u : Store) :=
  decide (s.block = u.block ∧ s.pc = u.pc ∧ s.area = u.area.sub θ ∧ s.loc = u.loc) &&
  u.words.all fun p => (s.get p.1).any fun x => decide (norm x = substitute θ p.2)

theorem any_some {a : Option α} {f : α → Bool} (ok : a.any f = true) :
    ∃ x, a = some x ∧ f x = true := by
  cases a <;> first | contradiction | exact ⟨_,rfl,ok⟩

theorem agrees_ok {id : Nat} (r : Models ρ t v s) (ok : agrees θ s u) (mode : BIR.Mode) :
    source id mode s v = source id mode u v ∧ Models (instantiate θ ρ) t v u := by
  obtain ⟨h,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨block,pc,area,loc⟩ := of_decide_eq_true h
  refine ⟨by rw [source,source,block,pc],?_,?_,?_⟩
  · have reg := r.reg
    rw [area] at reg
    generalize u.area = a at reg ⊢
    cases a with
    | empty => cases reg; exact .empty
    | array => cases reg; exact .array (by assumption) (by assumption)
    | slice =>
      simp only [Area.sub] at reg
      cases reg with
      | slice ptr len lt small =>
        rw [substitute_ok] at ptr len
        exact .slice ptr len lt small
  · intro nonempty
    rw [← loc]
    apply r.mem
    rw [area]
    generalize u.area = a at nonempty ⊢
    cases a <;> first | exact nonempty | intro bad; cases bad
  · intro p mem
    obtain ⟨x,hit,eq⟩ := any_some (List.all_eq_true.mp all _ mem)
    rw [r.get hit,← norm_eval ρ x,of_decide_eq_true eq,substitute_ok]

def fits (θ : Sub) (old : Value) : Value → Bool
  | .unknown => true
  | .word y => match old with
    | .word x => decide (norm x = substitute θ y)
    | _ => false
  | .input y w => (old.narrow w).any fun v => match v with
    | .word x => decide (norm x = substitute θ y)
    | _ => false
  | other => decide (old = other)

variable {b : World} {θ : Sub} {σ : Inputs}

def withArgs (b : World) (ρ : Inputs) := {b with arg := ρ}

theorem fits_ok (geo : Arch.Layout b) (den : Holds b v x) (small : v < 2^64)
    (ok : fits θ x y) : Holds (withArgs b (instantiate θ b.arg)) v y := by
  cases y with
  | unknown => trivial
  | word a =>
    cases x <;> try contradiction
    rename_i z
    change v = a.eval (instantiate θ b.arg)
    rw [← substitute_ok,← of_decide_eq_true (show decide (norm z = substitute θ a) = true from ok),norm_eval]
    exact den
  | input a w =>
    obtain ⟨u,n,h⟩ := any_some (a := x.narrow w)
      (f := fun u => match u with | .word z => decide (norm z = substitute θ a) | _ => false) ok
    cases u <;> try contradiction
    rename_i z
    change v%2^w = a.eval (instantiate θ b.arg)
    rw [← substitute_ok,← of_decide_eq_true (show decide (norm z = substitute θ a) = true from h),norm_eval]
    exact narrow geo den small n
  | _ => simp only [fits,decide_eq_true_eq] at ok; subst x; exact den

def bank (θ : Sub) (x y : Bank) :=
  (List.finRange 16).all fun i => fits θ (x i.val) (y i.val)

theorem bank_ok (geo : Arch.Layout b) (valid : BankOK b x regs) (ok : bank θ x y) :
    BankOK (withArgs b (instantiate θ b.arg)) y regs := by
  intro i
  obtain ⟨v,h,d⟩ := valid i
  exact ⟨v,h,fits_ok geo d v.toNat_lt (List.all_eq_true.mp ok _ (List.mem_finRange i))⟩

def savedBank (j : Jump) : Bank := fun i => if i == 4 then .stack j.sp else j.regs i
def masked (j : Jump) := {j with regs := Target.preserve j.regs}
def saved (θ : Sub) (x : Option Jump) (y : Option Jump) :=
  match x,y with
  | _,none => true
  | some a,some d => decide (a.pc = d.pc ∧ a.buffer = d.buffer) &&
      bank θ (savedBank a) (savedBank (masked d))
  | _,_ => false

theorem saved_ok (geo : Arch.Layout b) (valid : Saved b j x) (ok : saved θ x y) :
    Saved (withArgs b (instantiate θ b.arg)) j (y.map masked) := by
  intro q hq
  obtain ⟨d,rfl,rfl⟩ := Option.map_eq_some_iff.mp hq
  cases x with
  | none => contradiction
  | some a =>
    obtain ⟨k,eq,pc,buf,pos,_,gp⟩ := valid a rfl
    obtain ⟨same,regs⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,v⟩ := of_decide_eq_true same
    exact ⟨k,eq,pc.trans p,buf.trans (congrArg (ptr b.sp) v),pos,preserve_twice _,bank_ok geo gp regs⟩

def cellsFit (θ : Sub) (xs ys : List Target.Cell) :=
  ys.all fun y => xs.any fun x =>
    decide (x.addr = y.addr ∧ x.width = y.width ∧ x.width ≤ 64) && fits θ x.data y.data

theorem cells_ok (geo : Arch.Layout b) (valid : Memory b xs m) (ok : cellsFit θ xs ys) :
    Memory (withArgs b (instantiate θ b.arg)) ys m := by
  refine ⟨valid.text,valid.ret,valid.got,valid.writable,?_⟩
  intro y mem
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok y mem)
  obtain ⟨same,matchVal⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨addr,w,le⟩ := of_decide_eq_true same
  obtain ⟨alloc,v,get,den,small⟩ := valid.cells _ hx
  have lt := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 2 > 0) le)
  rw [← addr,← w]
  exact ⟨alloc,v,get,fits_ok geo den lt matchVal,small⟩

def blank (f : File) : File :=
  {f with flags := .unknown,jump := f.jump.map masked,xmm := fun _ => .unknown}

def fileFit (θ : Sub) (f g : File) :=
  decide (f.pc = g.pc ∧ f.serial = g.serial) && bank θ f.gp g.gp &&
  cellsFit θ f.cells g.cells && saved θ f.jump g.jump

theorem layout_args (l : Arch.Layout b) (σ : Inputs) : Arch.Layout (withArgs b σ) :=
  ⟨l.ready,l.stack,l.ret,l.tls,l.wire,l.low,l.high,l.placed,l.separate,l.outside,l.got,l.call,l.buffer⟩

theorem safe_args (v : Safe b lo m) (σ : Inputs) : Safe (withArgs b σ) lo m :=
  ⟨⟨v.geo.deep,v.geo.stack,v.geo.linear,v.geo.separate,v.geo.got,v.geo.call,v.geo.buffer,v.geo.distinct⟩,
    v.stack,v.caller⟩

theorem resident_args (v : Resident b lo m base t) (σ : Inputs) : Resident (withArgs b σ) lo m base t := by
  cases v with
  | empty => exact .empty
  | slice h => exact .slice h
  | array h a => exact .array h a

theorem file_ok (r : Rel b j n f m) (ok : fileFit θ f g) :
    Rel (withArgs b (instantiate θ b.arg)) j n (blank g) m := by
  simp only [fileFit,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pc,serial⟩,gp⟩,mem⟩,jump⟩ := ok
  exact ⟨layout_args r.layout _,r.pc.trans pc,bank_ok r.layout r.gp gp,fun _ => trivial,
    unknown _ _,r.mx,cells_ok r.layout r.mem mem,saved_ok r.layout r.jump jump,serial.symm.trans r.serial⟩

def uses (k : Nat) : Value → Bool
  | .word x | .input x _ => free k x
  | _ => true

def bankFree (k : Nat) (g : Bank) := (List.finRange 16).all fun i => uses k (g i.val)

def fileFree (k : Nat) (f : File) :=
  bankFree k f.gp && bankFree k f.xmm && (f.cells.all fun c => uses k c.data) &&
    f.jump.all fun j => bankFree k (savedBank j)

theorem fresh_value (e : Same k b.arg σ) (v : Holds b a x) (ok : uses k x) :
    Holds (withArgs b σ) a x := by
  cases x <;> try exact v
  all_goals
    simp only [uses] at ok
    simp only [Holds,withArgs,← e.expr ok]
    exact v

theorem fresh_bank (e : Same k b.arg σ) (v : BankOK b g regs) (ok : bankFree k g) :
    BankOK (withArgs b σ) g regs := by
  intro i
  obtain ⟨x,h,d⟩ := v i
  exact ⟨x,h,fresh_value e d (List.all_eq_true.mp ok _ (List.mem_finRange i))⟩

theorem fresh_file (e : Same k b.arg σ) (v : Rel b j n (blank f) m) (ok : fileFree k (blank f)) :
    Rel (withArgs b σ) j n (blank f) m := by
  obtain ⟨left,jump⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨banks,cells⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨gp,vec⟩ := Bool.and_eq_true_iff.mp banks
  refine ⟨layout_args v.layout _,v.pc,fresh_bank e v.gp gp,
    fun i => fresh_value e (v.vec i) (List.all_eq_true.mp vec _ (List.mem_finRange i)),
    unknown _ _,v.mx,⟨v.mem.text,v.mem.ret,v.mem.got,v.mem.writable,?_⟩,?_,v.serial⟩
  · intro a mem
    obtain ⟨alloc,x,read,den,lt⟩ := v.mem.cells a mem
    exact ⟨alloc,x,read,fresh_value e den (List.all_eq_true.mp cells _ mem),lt⟩
  · intro q hq
    obtain ⟨k,eq,pc,buf,pos,fixed,valid⟩ := v.jump q hq
    rw [hq] at jump
    exact ⟨k,eq,pc,buf,pos,fixed,fresh_bank (g := savedBank q) e valid jump⟩

end Oath.X64.LLVM.Loops
