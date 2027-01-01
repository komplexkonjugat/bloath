import OathKernel.Factor

/- A proof may be developed with its own local grant numbering. The
   consumer gives each local grant an external slot or an earlier proof
   with precisely the given subject and conclusion. This is a compilation
   argument. The checker receives only its ordinary final byte frames. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

structure Exported where
  subject : Nat
  fact : Fact

inductive ImportFrom where
  | external (i : Nat)
  | proved (top used : Nat)

abbrev ImportMap := Nat → ImportFrom

def ImportFrom.mask : ImportFrom → Nat
  | .external i => single i
  | .proved _ z => z

def Authorizes (t : Table) (g : Grants) (prior : List Exported)
    (port : Grant) : ImportFrom → Prop
  | .external i => g[i]? = some port
  | .proved a z => hd t a = .top ∧ ⟨port.identity,a,port.statement,z⟩ ∈ prior

def Wired (t : Table) (g h : Grants) (prior : List Exported) (f : ImportMap) :=
  ∀ i c, h[i]? = some c → Authorizes t g prior c (f i)

def PresentsExports (o : Book) (prior : List Exported) :=
  ∀ x ∈ prior, ∃ j : Nat, o.facts[j]? = some x.fact

def translates (f : ImportMap) (x y : Nat) :=
  ∀ j, hit y j = true ↔ ∃ i, hit x i = true ∧ hit (f i).mask j = true

def collectBits (f : ImportMap) (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if hit x n then union (collectBits f x n) (f n).mask else collectBits f x n

def charge (f : ImportMap) (r : Row) :=
  if r.op = 31 then 0 else if r.op = 32 then
    match f r.e with
    | .external _ => 1
    | .proved a _ => if a = r.a then 0 else 2
  else 1

def bill (f : ImportMap) : List Row → Nat
  | [] => 0
  | r::rs => charge f r + bill f rs

def payloadCost (f : ImportMap) (pin cert : Bytes) :=
  bill f ((openProof pin cert).getD [])

variable {f : ImportMap} {i j k x y w z n m : Nat} {rs ss : List Row} {r : Row}
    {t v : Table} {h g : Grants} {prev : List Exported} {b o : Book}

theorem translates.zero (f : ImportMap) : translates f 0 0 := by
  intro j
  simp only [hit_zero,Bool.false_eq_true,false_and,exists_false]

theorem translates.one (f : ImportMap) (small : i < 64) :
    translates f (single i) (f i).mask := by
  intro j
  simp only [hit_single small,decide_eq_true_eq,exists_eq_left']

theorem translates.both (l : translates f x y) (r : translates f w z) :
    translates f (union x w) (union y z) := by
  intro j
  simp only [hit_union,Bool.or_eq_true,l j,r j]
  constructor
  · rintro (⟨i,p,q⟩|⟨i,p,q⟩)
    · exact ⟨i,.inl p,q⟩
    exact ⟨i,.inr p,q⟩
  rintro ⟨i,p|p,q⟩
  · exact .inl ⟨i,p,q⟩
  exact .inr ⟨i,p,q⟩

theorem collect_exact_bits (f : ImportMap) (x n j : Nat) :
    hit (collectBits f x n) j = true ↔
      ∃ i, i < n ∧ hit x i = true ∧ hit (f i).mask j = true := by
  induction n with
  | zero =>
    simp only [collectBits,hit_zero,Bool.false_eq_true,Nat.not_lt_zero,false_and,exists_false]
  | succ n ih =>
    rw [collectBits]
    constructor
    · intro ok
      have step : hit (collectBits f x n) j = true ∨
          (hit x n = true ∧ hit (f n).mask j = true) := by
        split at ok
        next yes =>
          rw [hit_union,Bool.or_eq_true] at ok
          exact ok.imp_right (fun k => ⟨yes,k⟩)
        exact .inl ok
      rcases step with a|a
      · obtain ⟨i,lt,h⟩ := ih.mp a
        exact ⟨i,Nat.lt_succ_of_lt lt,h⟩
      exact ⟨n,Nat.lt_succ_self _,a⟩
    rintro ⟨i,lt,u,v⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · have h := ih.mpr ⟨i,l,u,v⟩
      split
      · rw [hit_union,h]; rfl
      exact h
    rw [ite_eq_left u,hit_union,v,Bool.or_true]

theorem collect_translates (f : ImportMap) (x : Nat) : translates f x (collectBits f x 64) := by
  intro j
  rw [collect_exact_bits]
  refine ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,?_⟩
  rintro ⟨i,a,b⟩
  exact ⟨i,of_decide_eq_true (Bool.and_eq_true_iff.mp a).1,a,b⟩

theorem small_digits (a : x < 2^n) (b : y < 2^n)
    (e : ∀ j, j < n → (digit x j = true ↔ digit y j = true)) : x = y := by
  induction n generalizing x y with
  | zero =>
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b)).symm
  | succ n ih =>
    have half {x : Nat} (h : x < 2^(n+1)) : x/2 < 2^n := by
      rw [Nat.pow_succ,Nat.mul_comm] at h
      exact Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt h
        (Nat.le_trans (Nat.mul_le_mul_left 2 le) (Nat.mul_div_le ..)))
    have eq := ih (half a) (half b) (by
      intro j lt
      have z := e (j+1) (Nat.succ_lt_succ lt)
      simp only [digit,Nat.pow_succ,Nat.mul_comm (2^j),← Nat.div_div_eq_div_mul] at z
      exact z)
    have low := e 0 (Nat.zero_lt_succ _)
    simp only [digit,Nat.pow_zero,Nat.div_one,decide_eq_true_eq] at low
    have last : x%2 = y%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with l|l
      · rcases Nat.mod_two_eq_zero_or_one y with h|h
        · exact l.trans h.symm
        rw [l] at low
        cases low.mpr h
      exact l.trans (low.mp l).symm
    have h := Nat.mod_add_div x 2
    rw [last,eq,Nat.mod_add_div] at h
    exact h.symm

theorem translates.unique (a : translates f x y) (b : translates f x z)
    (l : y < 2^64) (r : z < 2^64) : y = z := by
  apply small_digits l r
  intro i lt
  have h := (a i).trans (b i).symm
  simp only [hit,decide_eq_true lt,Bool.true_and] at h
  exact h

theorem bill_append (f : ImportMap) (rs ss : List Row) : bill f (rs++ss) = bill f rs+bill f ss := by
  induction rs with
  | nil => rw [List.nil_append,bill,Nat.zero_add]
  | cons r rs ih => rw [List.cons_append,bill,ih,bill,Nat.add_assoc]

theorem bill_le (f : ImportMap) (rs : List Row) : bill f rs ≤ rs.length+rs.length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [bill,List.length_cons,Nat.succ_add,← Nat.add_assoc,Nat.add_comm]
    have l : charge f r ≤ 2 := by
      unfold charge
      repeat' first | (split) | decide
    exact Nat.add_le_add ih l

theorem bill_nodes (ok : readNodes t rs = some (v,[])) (f : ImportMap) :
    bill f rs = rs.length := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [readNodes] at ok
    split at ok <;> try contradiction
    rename_i tag
    dsimp only at ok
    split at ok <;> try contradiction
    have lt : r.op < 31 := by
      rcases tag with l|l|l
      · exact Nat.lt_trans l (by decide)
      all_goals rw [l]; decide
    rw [bill,charge,ite_eq_right (Nat.ne_of_lt lt),
      ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt lt)),ih ok,Nat.one_add,List.length_cons]
    cases ok

theorem PresentsExports.later (seen : PresentsExports b prev)
    (step : rs.foldlM (submit t g) b = some o) : PresentsExports o prev := by
  intro p h
  obtain ⟨i,q⟩ := seen p h
  exact ⟨i,retains_fact step q⟩

end OathKernel
