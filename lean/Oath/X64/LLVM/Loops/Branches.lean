import Oath.X64.LLVM.Loops.Facts

namespace Oath.X64.LLVM.Loops
open Oath.BIR.Generic (Integer calculate bits)
set_option backward.match.sparseCases false

def condition (x : Expr) (b : Bool) : Fact :=
  match x with
  | .bin (.lt false) _ x y => if b then .lt x y else .le y x
  | .bin (.le false) _ x y => if b then .le x y else .lt y x
  | .bin .eq _ x y => .eq x y b
  | .bin .ne _ x y => .eq x y (!b)
  | x => .test x b

theorem cond_iff (ρ : Inputs) (x : Expr) (b : Bool) :
    (condition (norm x) b).trueAt ρ ↔ decide (x.eval ρ = 1) = b := by
  conv => rhs; rw [← norm_eval ρ x]
  generalize norm x = u
  unfold condition
  split <;> try rfl
  all_goals
    cases b <;> simp only [Fact.trueAt,Expr.eval,Op.run,Integer.value,Bool.false_and,
      Bool.false_eq_true,ite_false,ite_true,Int.ofNat_lt,Int.ofNat_le,Bool.toNat_eq_one,
      decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le,Nat.not_lt,ne_eq,Bool.not_false,
      Bool.not_true,Decidable.not_not]

def ordered (fs : Facts) (x y : Expr) : Rule fs (fun ρ => x.eval ρ < y.eval ρ) :=
  (below fs x y).or fun _ => match x,y with
    | .lit n,y =>
      if h : .le y (.lit n) ∈ fs then .no else
      findRule fs _ fun
        | .le (.lit m) z =>
          if h : m = n+1 ∧ y = z then .yes (by
            obtain ⟨rfl,rfl⟩ := h
            exact fun _ _ e => e)
          else .no
        | _ => .no
    | _,_ => .no

def nonStrict (fs : Facts) (x y : Expr) : Rule fs (fun ρ => x.eval ρ ≤ y.eval ρ) :=
  (proveLE fs x y).or fun _ => match y with
    | .lit n => if h : Fact.lt x (.lit (n+1)) ∈ fs then
        .yes fun ρ env => Nat.le_of_lt_succ (env _ h : x.eval ρ < n+1)
      else .no
    | _ => .no

def matched (fs : Facts) (x y : Expr) (b : Bool) :
    Rule fs (fun ρ => decide (x.eval ρ = y.eval ρ) = b) :=
  if h : Fact.eq x y b ∈ fs then .yes fun _ env => env _ h
  else match x with
  | .lit 0 =>
    if h : b = false ∧ Fact.lt (.lit 0) y ∈ fs then
      .yes (by intro ρ e; rw [h.1]; exact decide_eq_false (Nat.ne_of_lt (e _ h.2)))
    else if h : b = true ∧ Fact.le y (.lit 0) ∈ fs then
      .yes (by intro ρ e; rw [h.1]; exact decide_eq_true (Nat.eq_zero_of_le_zero (e _ h.2)).symm)
    else .no
  | .bin .add w i (.lit d) =>
    if hd : d = 1 then
      match unitBound fs w i y with
      | .no => .no
      | .yes bound =>
        if h : b = false ∧ Fact.lt (.bin .add w i (.lit d)) y ∈ fs then
          .yes (by intro ρ e; rw [h.1]; exact decide_eq_false (Nat.ne_of_lt (e _ h.2)))
        else if h : b = true ∧ Fact.le y (.bin .add w i (.lit d)) ∈ fs then
          .yes (by
            intro ρ e
            rw [h.1]
            refine decide_eq_true (Nat.le_antisymm ?_ (e _ h.2))
            rw [Expr.eval,Op.run,Expr.eval,hd,Nat.mod_eq_of_lt (bound ρ e).2]
            exact (bound ρ e).1)
        else .no
    else .no
  | .bin .shr _ n (.lit 48) =>
    if h : b = true ∧ y = .lit 0 then findRule fs _ fun
      | .extent _ m =>
        if same : m = n then .yes (by
          intro ρ _ dom
          rw [h.1,h.2,Expr.eval,Expr.eval,Op.run,Expr.eval,← same]
          exact decide_eq_true (Nat.div_eq_of_lt (BIR.Opt.Release.linux_extent dom).2.1))
        else .no
      | _ => .no
    else .no
  | _ => .no

theorem valid_pointer (h : BIR.Opt.Release.Platform.linux.extent a n = true) :
    bits (· || ·) 8 (decide (a ≠ 0)).toNat (decide (n = 0)).toNat ≠ 0 := by
  have pair := (BIR.Opt.Release.linux_extent h).1
  rcases pair with rfl|ne
  · cases decide (a ≠ 0) <;> decide
  · rw [decide_eq_true ne]
    cases decide (n = 0) <;> decide

def pointerTest (fs : Facts) (x y : Expr) (b : Bool) :
    Rule fs (fun ρ => decide (x.eval ρ = y.eval ρ) = b) :=
  if h : y = .lit 0 ∧ b = false then findRule fs _ fun
    | .extent p n =>
      if k : x = .bin .bor 8 (.bin .ne 64 p (.lit 0)) (.bin .eq 64 n (.lit 0)) then
        .yes (by
          intro ρ _ dom
          rw [h.1,h.2,k]
          exact decide_eq_false (valid_pointer dom))
      else .no
    | _ => .no
  else .no

def testRule (fs : Facts) (x : Expr) (b : Bool) :
    Rule fs (fun ρ => decide (x.eval ρ = 1) = b) :=
  match x with
  | .lit n =>
    if h : decide (n = 1) = b then .yes fun _ _ => h else .no
  | .bin (.lost false .add) w x y =>
    if h : b = false then match safeAdd fs w x y with
      | .no => .no
      | .yes fit => .yes (by
        intro ρ env
        have fits : (Integer.mk w false).fits (↑(x.eval ρ) + ↑(y.eval ρ)) = true := by
          rw [← Int.natCast_add]
          exact decide_eq_true (show (0:Int) ≤ ↑(x.eval ρ+y.eval ρ) ∧
            ↑(x.eval ρ+y.eval ρ) < (↑(2^w : Nat) : Int) from ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (fit ρ env)⟩)
        rw [h,Expr.eval,Op.run,calculate]
        simp only [Integer.value,Bool.false_and,Bool.false_eq_true,ite_false,fits,ite_true]
        rfl)
    else .no
  | _ => .no

def solve (fs : Facts) (f : Fact) : Rule fs (fun ρ => f.trueAt ρ) :=
  if h : f ∈ fs then .yes fun _ env => env _ h else
  match f with
  | .lt x y => ordered fs x y
  | .le x y => nonStrict fs x y
  | .test x b => testRule fs x b
  | .eq x y b =>
    (matched fs x y b).or fun _ =>
      match matched fs y x b with
      | .yes rev => .yes (by
          intro ρ env
          have v := rev ρ env
          simp only [eq_comm (a := x.eval ρ) (b := y.eval ρ)]
          exact v)
      | .no => pointerTest fs x y b
  | .extent .. => .no

def known (fs : Facts) (x : Expr) (b : Bool) : Rule fs (fun ρ => decide (x.eval ρ = 1) = b) :=
  match solve fs (condition (norm x) b) with
  | .no => .no
  | .yes h => .yes fun ρ env => (cond_iff ρ x b).mp (h ρ env)

def select (fs : Facts) (x : Expr) : Option Bool :=
  match known fs x true with
  | .yes _ => some true
  | .no => match known fs x false with
    | .yes _ => some false
    | .no => none

theorem selected (h : select fs x = some b) (env : TrueAt fs ρ) :
    decide (x.eval ρ = 1) = b := by
  unfold select at h
  split at h
  · cases h; exact ‹Entails ..› ρ env
  · split at h <;> cases h
    exact ‹Entails ..› ρ env

end Oath.X64.LLVM.Loops
