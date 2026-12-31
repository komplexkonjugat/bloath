import OathKernel.Dependent.Obligations
import OathKernel.GraphCheck.Wire

/- Syntax trees are independent of arena layout and dictionary addresses.
   The inverse below is for injectivity; the executable consumer compares
   the actual request with the independently reconstructed trees. -/
namespace OathKernel.Dependent
open Oath (Prim Term)

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

private def digits : Nat → Nat → Tree
  | 0,_ | _,0 => .nil
  | f+1,n+1 => .fork (if n % 2 = 0 then .nil else .fork .nil .nil) (digits f (n/2))

def number (n : Nat) := digits n n

private def readNumber : Tree → Nat
  | .nil => 0
  | .fork a b => 2 * readNumber b + (if a = .nil then 1 else 2)

private theorem digits_ok (f n : Nat) (l : n ≤ f) : readNumber (digits f n) = n := by
  induction f generalizing n with
  | zero => have : n = 0 := Nat.eq_zero_of_le_zero l
            subst n; rfl
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have e := Nat.div_add_mod n 2
      have le : n/2 ≤ n := by
        have a : n/2 ≤ 2*(n/2) := by rw [Nat.two_mul]; exact Nat.le_add_right ..
        exact Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e))
      rw [digits,readNumber,ih _ (Nat.le_trans le (Nat.le_of_succ_le_succ l))]
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] at e ⊢ <;> exact congrArg Nat.succ e

private theorem number_ok (n : Nat) : readNumber (number n) = n := digits_ok _ _ .refl

private def prim : Prim → Nat
  | .nat => 0 | .zero => 1 | .succ => 2 | .natElim => 3
  | .vector => 4 | .nil => 5 | .cons => 6 | .vecElim => 7
  | .id => 8 | .refl => 9 | .idElim => 10
  | .sigma => 11 | .pair => 12 | .first => 13 | .second => 14
  | .bool => 15 | .yes => 16 | .no => 17 | .boolElim => 18 | .boolElim1 => 19
  | .list => 20 | .empty => 21 | .link => 22 | .listElim => 23 | .listElim1 => 24

private def symbols : List Prim :=
  [.nat,.zero,.succ,.natElim,.vector,.nil,.cons,.vecElim,.id,.refl,.idElim,.sigma,
   .pair,.first,.second,.bool,.yes,.no,.boolElim,.boolElim1,.list,.empty,.link,.listElim,.listElim1]

private theorem prim_ok (p : Prim) : nth symbols (prim p) = some p := by cases p <;> rfl

def term : Term → Tree
  | .var i => .fork (number 0) (number i)
  | .univ i => .fork (number 1) (number i)
  | .con p => .fork (number 2) (number (prim p))
  | .glob i => .fork (number 3) (number i)
  | .app f x => .fork (number 4) (.fork (term f) (term x))
  | .pi A B => .fork (number 5) (.fork (term A) (term B))
  | .lam A b => .fork (number 6) (.fork (term A) (term b))

private def label (name : String) :=
  name.toUTF8.data.toList.foldr (fun c xs => Tree.fork (number c.toNat) xs) .nil

def subject (name : String) (transparent : Bool) (A body : Term) :=
  Tree.fork (number (if transparent then 7 else 8)) (.fork (label name) (.fork (term A) (term body)))

private def readTerm : Tree → Option Term
  | .nil => none
  | .fork h args =>
    match readNumber h with
    | 0 => some (.var (readNumber args))
    | 1 => some (.univ (readNumber args))
    | 2 => Term.con <$> nth symbols (readNumber args)
    | 3 => some (.glob (readNumber args))
    | n =>
      match args with
      | .nil => none
      | .fork a b =>
        let op := if n = 4 then Term.app else if n = 5 then Term.pi else Term.lam
        op <$> readTerm a <*> readTerm b

private theorem term_ok (t : Term) : readTerm (term t) = some t := by
  induction t <;> simp [term,readTerm,number_ok,prim_ok, *] <;> rfl

theorem term_injective (h : term a = term b) : a = b :=
  Option.some.inj ((term_ok a).symm.trans ((congrArg readTerm h).trans (term_ok b)))

def Encodes (t : Table) (i : Nat) (v : Tree) :=
  ∀ η d, Model η t d → ∀ ρ, (d i ρ).1 = v

private theorem pair (h : hd t i = .fork j k) (a : Encodes t j x) (b : Encodes t k y) :
    Encodes t i (.fork x y) := by
  intro η d m ρ
  rw [m.atHead h,meaning,a η d m ρ,b η d m ρ]

-- Tags, de Bruijn indices and relocated slots are shared across many
-- occurrences. Certify the bounded numerals once in descriptor order.
-- Each entry carries a proof specific to this address and this frame.
structure Numeral (t : Table) where
  index : Nat
  value : Nat
  valid : Encodes t index (number value)

abbrev Numbers (t : Table) := Array (Option (Numeral t))

variable {t : Table}

private def lookup (ns : Numbers t) (i : Nat) : Option {n // Encodes t i (number n)} := do
  let some x ← ns[i]? | none
  if e : x.index = i then return ⟨x.value,e ▸ x.valid⟩
  none

private def numeral (ns : Numbers t) (i : Nat) : Option (Numeral t) := do
  match h : hd t i with
  | .nil => return ⟨i,0,by intro η d m ρ; rw [m.atHead h]; rfl⟩
  | .fork j k =>
    let a ← lookup ns j
    let b ← lookup ns k
    let n := 2*b.val + a.val + 1
    guard (a.val ≤ 1 && n ≤ 65535)
    if eq : Tree.fork (number a.val) (number b.val) = number n then
      return ⟨i,n,eq ▸ pair h a.property b.property⟩
    none
  | _ => none

def numbers (t : Table) : Oath.Run (Numbers t) := go t.size #[]
where
  go : Nat → Numbers t → Oath.Run (Numbers t)
    | 0,ns => pure ns
    | n+1,ns => do
      Oath.tick
      let v := numeral ns ns.size
      go n (ns.push v)

private abbrev At (t : Table) (x : Tree) := (i : Nat) → Oath.Run (PLift (Encodes t i x))

private def fork {x y : Tree} (left : At t x) (right : At t y) : At t (.fork x y) := fun i => do
  match h : hd t i with
  | .fork j k =>
    let a ← left j
    let b ← right k
    return ⟨pair h a.down b.down⟩
  | _ => failure

private def num (ns : Numbers t) (n : Nat) : At t (number n) := fun i => do
  let some a := lookup ns i | failure
  if eq : a.val = n then return ⟨eq ▸ a.property⟩
  failure

-- After the linear descriptor pass, each term constructor takes one tick
-- and a bounded number of lookups. Do not construct an expanded syntax
-- tree before checking fuel: `term` here occurs only in erased proofs.
def encodesTerm (ns : Numbers t) : (a : Term) → At t (term a)
  | .var n,i => Oath.tick *> fork (num ns 0) (num ns n) i
  | .univ n,i => Oath.tick *> fork (num ns 1) (num ns n) i
  | .con c,i => Oath.tick *> fork (num ns 2) (num ns (prim c)) i
  | .glob n,i => Oath.tick *> fork (num ns 3) (num ns n) i
  | .app a b,i => Oath.tick *> fork (num ns 4) (fork (encodesTerm ns a) (encodesTerm ns b)) i
  | .pi a b,i => Oath.tick *> fork (num ns 5) (fork (encodesTerm ns a) (encodesTerm ns b)) i
  | .lam a b,i => Oath.tick *> fork (num ns 6) (fork (encodesTerm ns a) (encodesTerm ns b)) i

private def letters (ns : Numbers t) : (bs : List UInt8) →
    At t (bs.foldr (fun c xs => Tree.fork (number c.toNat) xs) .nil)
  | [],i => do
    Oath.tick
    if h : hd t i = .nil then return ⟨by intro η d m ρ; rw [m.atHead h]; rfl⟩
    failure
  | c::cs,i => Oath.tick *> fork (num ns c.toNat) (letters ns cs) i

def encodesSubject (ns : Numbers t) (name : String) (visible : Bool) (A body : Term) :
    At t (subject name visible A body) :=
  fork (num ns (if visible then 7 else 8))
    (fork (letters ns name.toUTF8.data.toList) (fork (encodesTerm ns A) (encodesTerm ns body)))

end OathKernel.Dependent
