import OathKernel.FanRequests

/- The final client receives n+1 grants in order. It reads one grant
   and then alternates a new grant with a conjunction introduction.
   The atom in branch i uses provider i+1, distinct from provider 0. -/
namespace OathKernel.Fan

set_option backward.match.sparseCases false
set_option maxHeartbeats 1100000

inductive TreeOf (t : Table) : Grants → Nat → Nat → Prop where
  | first {a e} :
      hd t a = .atom 1 1 → hd t e = .disj 56 a → TreeOf t #[⟨e,1⟩] e 0
  | more {g x n a e b} :
      TreeOf t g x n → hd t a = .atom 1 (n+2) → hd t e = .disj 56 a →
      hd t b = .conj x e → TreeOf t (g.push ⟨e,1⟩) b (n+1)

variable {t u : Table} {g h : Grants} {b y x i j k l n z w : Nat} {ps rs ds : List Row}
  {o : Book} {c : Grant}

theorem TreeOf.size (a : TreeOf t g b n) : g.size = n+1 := by
  induction a with
  | first => rfl
  | more _ _ _ _ ih => rw [Array.size_push,ih]

theorem TreeOf.typed (a : TreeOf t g b n) : formula t b := by
  cases a with
  | first _ e | more _ _ _ e => rw [formula,e]

theorem TreeOf.ports (a : TreeOf t g b n) (ctx : Context t) (lim : n < 64) : Ports t g := by
  induction a with
  | first _ e =>
    exact (Ports.empty _).push ctx (by rw [formula,e]) (by decide)
  | more p _ e _ ih =>
    exact (ih (Nat.lt_of_succ_lt lim)).push ctx (by rw [formula,e]) (by rw [p.size]; exact lim)

def Extends (g h : Grants) := ∀ (i : Nat) c, g[i]? = some c → h[i]? = some c

theorem Extends.push (a : Extends (g.push c) h) : Extends g h := by
  intro i r e
  apply a
  have lt := (Array.getElem?_eq_some_iff.mp e).1
  rw [Array.getElem?_push_lt lt,← Array.getElem?_eq_getElem lt]
  exact e

theorem TreeOf.trace (a : TreeOf t g b n) (ctx : Context t) (lim : n < 64) (ext : Extends g h) :
    ∃ rs o z, ∃ i : Nat, Small rs ∧ rs.foldlM (submit t h) {} = some o ∧
      o.facts[i]? = some ⟨0,b,z⟩ ∧ rs.length = n*2+1 ∧ bill solved rs = n ∧
      ∀ j, j ≤ n → hit z j = true := by
  induction a with
  | @first x e _ orHead =>
    have f : formula t e := by rw [formula,orHead]
    have v := get_ok ctx f (ext 0 _ rfl) {}
    refine ⟨[get e 0],takeFact {} e (single 0),single 0,0,Small.single (by simp [get,Row.small,ctx.word f]),
      ?_,rfl,rfl,rfl,?_⟩
    · simp [v]
    intro j lt
    rw [hit_single (by decide : 0 < 64),Nat.eq_zero_of_le_zero lt]; rfl
  | @more g x n a e b prev _ orHead conjHead ih =>
    obtain ⟨rs,o,z,i,sm,log,has,len,cost,uses⟩ := ih (Nat.lt_of_succ_lt lim) ext.push
    have f : formula t e := by rw [formula,orHead]
    have fb : formula t b := by rw [formula,conjHead]
    have v := get_ok ctx f (ext g.size _ Array.getElem?_push_size) o
    rw [prev.size] at v
    let m := takeFact o e (single (n+1))
    have l : m.facts[i]? = some ⟨0,x,z⟩ := by
      have li := (Array.getElem?_eq_some_iff.mp has).1
      rw [show m.facts = o.facts.push _ from rfl,Array.getElem?_push_lt li,
        ← Array.getElem?_eq_getElem li]
      exact has
    have r : m.facts[o.facts.size]? = some ⟨0,e,single (n+1)⟩ := Array.getElem?_push_size
    have p := pair_ok (g := h) ctx conjHead l r
    let tail := [get e (n+1),pairRow b i o.facts.size]
    have bound : o.facts.size < 65536 := by
      have small := Nat.le_trans (fold_facts log) (Nat.le_of_eq len)
      exact Nat.lt_of_le_of_lt (Nat.le_trans small
        (Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_succ_lt lim))))) (by decide)
    have hi := Nat.lt_trans (Array.getElem?_eq_some_iff.mp has).1 bound
    have hn := Nat.lt_trans lim (by decide : 64 < 65536)
    have st : Small tail := by
      intro row mem
      simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> simp [get,pairRow,Row.small,ctx.word f,ctx.word fb,hi,hn,bound]
    refine ⟨rs++tail,takeFact m b (union z (single (n+1))),_,m.facts.size,
      Small.both.mpr ⟨sm,st⟩,?_,Array.getElem?_push_size,?_,?_,?_⟩
    · rw [checked_prefix,log]
      change tail.foldlM (submit t h) o = _
      change submit t h o (get e (n+1)) = some m at v
      simp [tail,v,p]
    · rw [List.length_append,len,Nat.succ_mul,Nat.add_assoc,Nat.add_assoc]; rfl
    · rw [bill_append,cost]; rfl
    intro j le
    rw [hit_union,hit_single lim,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le le with lt|rfl
    · exact .inl (uses _ (Nat.le_of_lt_succ lt))
    exact .inr (decide_eq_true rfl)

theorem TreeOf.collector (a : TreeOf t g b n) (ctx : Context t) (lim : n < 64) :
    ∃ pin cert z, Frame t g b z (n*2+1) n pin cert ∧ ∀ j, j ≤ n → hit z j = true := by
  obtain ⟨rs,_,z,_,sm,log,has,len,cost,uses⟩ := a.trace ctx lim (h := g) (fun _ _ => id)
  have l : n*2+1 ≤ 128 := Nat.le_trans (Nat.succ_le_succ
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ lim))) (by decide)
  obtain ⟨pin,cert,e⟩ := frame ctx (a.ports ctx lim) a.typed sm log has len cost l
  exact ⟨pin,cert,z,e,uses⟩

end OathKernel.Fan
