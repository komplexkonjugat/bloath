import Oath.X64.LLVM.Loops.Words

namespace Oath.X64.LLVM.Loops
open Oath.BIR.Opt.Release (Platform)
set_option backward.match.sparseCases false

-- A failed rule means "unknown". In particular a failed attempt to
-- derive a branch never constitutes evidence for the other branch.
inductive Proof (p : Prop) : Type
  | yes (ok : p)
  | no

def Proof.or (p : Proof a) (q : Unit → Proof a) :=
  match p with | .yes h => Proof.yes h | .no => q ()

inductive Fact
  | test (x : Expr) (b : Bool)
  | lt (x y : Expr)
  | le (x y : Expr)
  | eq (x y : Expr) (b : Bool)
  | extent (ptr len : Expr)
  deriving DecidableEq

def Fact.trueAt (ρ : Inputs) : Fact → Prop
  | .test x b => decide (x.eval ρ = 1) = b
  | .lt x y => x.eval ρ < y.eval ρ
  | .le x y => x.eval ρ ≤ y.eval ρ
  | .eq x y b => decide (x.eval ρ = y.eval ρ) = b
  | .extent x y => Platform.linux.extent (x.eval ρ) (y.eval ρ) = true

abbrev Facts := List Fact
def TrueAt (fs : Facts) (ρ : Inputs) := ∀ f ∈ fs, f.trueAt ρ
def Entails (fs : Facts) (p : Inputs → Prop) := ∀ ρ, TrueAt fs ρ → p ρ
abbrev Rule (fs : Facts) (p : Inputs → Prop) := Proof (Entails fs p)

theorem TrueAt.cons (h : TrueAt fs ρ) (v : f.trueAt ρ) : TrueAt (f::fs) ρ := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact v
  · exact h g m

def findRule (fs : Facts) (p : Inputs → Prop)
    (tryOne : (f : Fact) → Proof (∀ ρ, TrueAt fs ρ → f.trueAt ρ → p ρ)) : Rule fs p :=
  let rec go (xs : Facts) (inList : ∀ x ∈ xs, x ∈ fs) : Rule fs p :=
    match xs with
    | [] => .no
    | x::xs => match tryOne x with
      | .yes h => .yes fun ρ env => h ρ env (env _ (inList x List.mem_cons_self))
      | .no => go xs fun f hf => inList f (List.mem_cons_of_mem _ hf)
  go fs fun _ h => h

def atMost (fs : Facts) (x y : Expr) : Rule fs (fun ρ => x.eval ρ ≤ y.eval ρ) :=
  if h : x = y then .yes fun _ _ => h ▸ Nat.le_refl _
  else if h : Fact.le x y ∈ fs then .yes fun _ env => env _ h
  else if h : Fact.lt x y ∈ fs then .yes fun _ env => Nat.le_of_lt (env _ h)
  else match x,y with
  | x,.lit m =>
    if h : x.top ≤ m then .yes fun ρ _ => Nat.le_trans (x.bounded ρ) h
    else findRule fs _ fun
      | .lt a (.lit n) =>
        if h : x = a ∧ n ≤ m+1 then .yes (by
          rintro ρ _ lt
          rw [h.1]; exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt h.2))
        else .no
      | _ => .no
  | .cut w a,b =>
    if h : a = b then .yes (by intro ρ _; rw [h,Expr.eval]; exact Nat.mod_le ..) else .no
  | .arg i w,.arg j k =>
    if h : i = j ∧ w ≤ k then .yes (by
      intro ρ _
      rw [h.1,Expr.eval,Expr.eval,← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h.2)]
      exact Nat.mod_le ..)
    else .no
  | _,_ => .no

def below (fs : Facts) (x y : Expr) : Rule fs (fun ρ => x.eval ρ < y.eval ρ) :=
  if h : Fact.lt x y ∈ fs then .yes fun _ env => env _ h
  else if h : y = .lit (x.top+1) then .yes fun ρ _ => by rw [h]; exact Nat.lt_succ_of_le (x.bounded ρ)
  else findRule fs _ fun
    | .lt a b =>
      match atMost fs b y with
      | .no => .no
      | .yes right =>
        if h : x = a then .yes (by
          intro ρ env lt
          rw [h]; exact Nat.lt_of_lt_of_le lt (right ρ env))
        else if h : x = average a b ∧ a.top < 2^32 ∧ b.top < 2^32 then .yes (by
          intro ρ env lt
          have avg := average_eval ρ h.2.1 h.2.2
          rw [h.1,average,Expr.eval,Nat.mod_eq_of_lt avg.2,avg.1]
          exact Nat.lt_of_lt_of_le (middle_lt lt) (right ρ env))
        else match x with
        | .bin .shr _ v (.lit k) =>
          if h : v = a then .yes (by
            intro ρ env lt
            rw [h,Expr.eval,Op.run,Expr.eval]
            exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_le lt (right ρ env)) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))))
          else .no
        | _ => .no
    | _ => .no

def limit (fs : Facts) (x : Expr) (n : Nat) : Rule fs (fun ρ => x.eval ρ < n) :=
  if h : x.top < n then .yes fun ρ _ => Nat.lt_of_le_of_lt (x.bounded ρ) h
  else match below fs x (.lit n) with | .yes h => .yes h | .no => .no

-- The no-wrap argument precedes both widening of the induction register
-- and the replacement of the strict post-test by inequality.
def unitBound (fs : Facts) (w : Nat) (x y : Expr) :
    Rule fs (fun ρ => x.eval ρ+1 ≤ y.eval ρ ∧ x.eval ρ+1 < 2^w) :=
  if h : Fact.lt x y ∈ fs ∧ y.top < 2^w then .yes (by
    intro ρ env
    have le := (equalityLatch rfl (env _ h.1 : x.eval ρ < y.eval ρ)).1
    exact ⟨le,Nat.lt_of_le_of_lt le (Nat.lt_of_le_of_lt (y.bounded ρ) h.2)⟩)
  else .no

def unitSafe (fs : Facts) (w : Nat) (x : Expr) : Rule fs (fun ρ => x.eval ρ+1 < 2^w) :=
  findRule fs _ fun
    | .lt _ y => match unitBound fs w x y with
      | .yes ok => .yes fun ρ env _ => (ok ρ env).2
      | .no => .no
    | _ => .no

def safeAdd (fs : Facts) (w : Nat) (x y : Expr) :
    Rule fs (fun ρ => x.eval ρ + y.eval ρ < 2^w) :=
  if h : x.top+y.top < 2^w then
    .yes fun ρ _ => Nat.lt_of_le_of_lt (Nat.add_le_add (x.bounded ρ) (y.bounded ρ)) h
  else if h : y = .lit 1 then
    match unitSafe fs w x with
    | .yes ok => .yes (by intro ρ env; rw [h]; exact ok ρ env)
    | .no => .no
  else findRule fs _ fun
    | .extent p n =>
      if h : x = .bin .mul 64 n (.lit 4) ∧ y = p ∧ w = 64 then .yes (by
        intro ρ _ domain
        obtain ⟨_,_,endOK⟩ := BIR.Opt.Release.linux_extent domain
        rw [h.1,h.2.1,h.2.2,Expr.eval,Op.run,Expr.eval,Nat.add_comm,Nat.mul_comm]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mod_le ..) _) endOK)
      else .no
    | _ => .no

def proveLE (fs : Facts) (x y : Expr) : Rule fs (fun ρ => x.eval ρ ≤ y.eval ρ) :=
  (atMost fs x y).or fun _ => match below fs x y with
    | .yes h => .yes fun ρ e => Nat.le_of_lt (h ρ e)
    | .no => .no

end Oath.X64.LLVM.Loops
