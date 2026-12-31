import OathKernel.Numerals
import OathKernel.Adaptive

/- Counts refer to actual rows of the checker. The unbounded separation
   concerns row syntax; only the last implication uses the byte encoding. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def DrainInstance (x : Tree) (n : Nat) :=
  ∃ ps qs v i j z, ps.length = n ∧ qs.length = 36 ∧
    load ps = some (goal v #[] 0 z 1) ∧ verify (goal v #[] 0 z 1) qs = some 0 ∧
    hd v 0 = .top ∧ hd v 1 = .nil ∧ hd v 2 = .var 0 ∧ hd v 3 = .right 2 ∧ hd v 4 = .right 3 ∧
    hd v j = .fold i 1 4 0 ∧ hd v z = .eq j 1 ∧
    (∀ ω d, Model ω v d → ∀ ρ, (d i ρ).1 = x) ∧
    (n+36 ≤ cap → check (n+36) (statement ps) (certificate ps qs) = .closed)

variable {t v : Table} {rs ss : List Row} {i j k n : Nat} {x : Tree} {f : Nat → Nat}

theorem DrainInstance.holds (instanceOK : DrainInstance x n) : drain x = .nil := by
  obtain ⟨ps,qs,v,i,j,z,_,_,ok,pass,a,b,c,e,g,h,s,value,_⟩ := instanceOK
  obtain ⟨sc,all⟩ := load_total ok
  obtain ⟨d,m⟩ := all (fun _ _ => False)
  change Model _ v d at m
  let ρ := plain (fun _ => .nil)
  have top : (d 0 ρ).2 := by rw [m.atHead a]; exact True.intro
  have goalOK := closed_entails (verify_sound sc all pass).entails m ρ top
  change (d z ρ).2 at goalOK
  rw [m.atHead s] at goalOK
  change (d j ρ).1 = (d 1 ρ).1 at goalOK
  rw [m.atHead h] at goalOK
  change Tree.fold (d 1 ρ).1 (fun a => (d 4 (set ρ 0 a)).1) (d i ρ).1 = (d 1 ρ).1 at goalOK
  rw [m.atHead b,value _ d m ρ] at goalOK
  have step : (fun t => (d 4 (set ρ 0 t)).1) = (fun t : Tree => t.right.right) := by
    funext y
    rw [m.atHead g]
    change (d 3 (set ρ 0 y)).1.right = _
    rw [m.atHead e]
    change (d 2 (set ρ 0 y)).1.right.right = _
    rw [m.atHead c]
    rfl
  change Tree.fold .nil (fun a => (d 4 (set ρ 0 a)).1) x = .nil at goalOK
  rwa [step] at goalOK

theorem drain_instance (block : Writes drainBase rs t) (arg : Holds t i (fun _ => x)) :
    DrainInstance x (rs.length+33) := by
  let call : Row := {op := 6,a := i,b := 1,c := 4}
  let eq : Row := {op := 9,a := t.size,b := 1}
  let last : Row := {op := 17,b := t.size+1,c := 1}
  let u := add t call.expr
  let v := add u eq.expr
  have z : value t 1 = true := value_mono block.read (i := 1) rfl
  have step : value t 4 = true := value_mono block.read (i := 4) rfl
  have ty : arity t call.expr = true := by
    change (value t i && value t 1 && value t 4 && decide (0 < 64)) = true
    rw [arg.data,z,step]; rfl
  have a : readNodes t [call] = some (u,[]) := by
    rw [readNodes,ite_eq_left (Or.inl (show call.op < 16 from of_decide_eq_true rfl)),ite_eq_left ty]
    rfl
  have cu : hd u t.size = .fold i 1 4 0 := by rw [hd,new_peek]; rfl
  have eqOK : arity u eq.expr = true := Bool.and_eq_true_iff.mpr
    ⟨show value u t.size = true by rw [value,cu],value_mono a z⟩
  have b : readNodes u [eq] = some (v,[]) := by
    rw [readNodes,ite_eq_left (Or.inl (show eq.op < 16 from of_decide_eq_true rfl)),ite_eq_left eqOK]
    rfl
  have both := append_read a b
  have tail := append_read block.read both
  have start := append_read drain_base block.read
  have ready := append_read start both
  have hv : hd v (t.size+1) = .eq t.size 1 := by
    rw [← show u.size = t.size+1 by simp only [u,add,Array.size_push],hd,new_peek]; rfl
  have fold := head_mono b cu
  have top : hd v 0 = .top := head_mono tail (p := .top) (i := 0) rfl
  have zero : hd v 1 = .nil := head_mono tail (p := .nil) (i := 1) rfl
  have data := value_mono both arg.data
  have subject := identify_mono tail (i := 1) rfl
  let ps := ((drainHeads ++ rs) ++ ([call] ++ [eq])) ++ [last]
  have len : ps.length = rs.length+33 := by
    simp only [ps,List.length_append,List.length_singleton]
    rw [Nat.add_comm drainHeads.length,Nat.add_assoc rs.length,Nat.add_assoc rs.length]
    rfl
  have ok : load ps = some (goal v #[] 0 (t.size+1) 1) := by
    have both' := append_read ready (show readNodes v [last] = some (v,[last]) from rfl)
    rw [load,both']
    simp [last,authorize,formula,top,hv,subject,goal]
  obtain ⟨qs,count,pass,short⟩ := drain_public tail data fold hv 1
  refine ⟨ps,qs,v,i,t.size,t.size+1,len,count,ok,pass,top,zero,
    head_mono tail (p := .var 0) (i := 2) rfl,head_mono tail (p := .right 2) (i := 3) rfl,
    head_mono tail (p := .right 3) (i := 4) rfl,fold,hv,
    fun _ _ m => arg.final start both m,?_⟩
  intro fit
  have bound : v.size ≤ cap := by
    have e : v.size+1 = ps.length := (request_count ok).2
    rw [len] at e
    exact Nat.le_of_succ_le (Nat.le_trans (Nat.le_of_eq e) (Nat.le_trans (Nat.le_add_right ..) fit))
  have size := Nat.le_trans (node_mono both) bound
  have room := size
  rw [read_size block.read] at room
  have word : t.size+1 < 65536 := index_word (by rw [formula,hv]) bound
  have iWord := small_slot arg size
  have sm : Small ps := by
    refine Small.both.mpr ⟨Small.both.mpr ⟨Small.both.mpr ⟨drain_short.1,block.small room⟩,
      Small.both.mpr ⟨Small.single ?_,Small.single ?_⟩⟩,Small.single ?_⟩
    · simp [call,Row.small,iWord]
    · simp [eq,Row.small,Nat.lt_trans (Nat.lt_succ_self t.size) word]
    simp [last,Row.small,word]
  rw [← len,← count]
  exact closed_iff.mpr (exact_check.mpr ⟨_,_,_,sm,short bound,rfl,rfl,Nat.le_refl _,
    by rw [len,count]; exact fit,ok,pass⟩)

theorem drain_family (h : Numeric f) :
    ∃ c, ∀ n : Nat, DrainInstance (units (f n)) (n+c) := by
  obtain ⟨c,rows⟩ := numerical_family h
  refine ⟨c+33,?_⟩
  intro n
  obtain ⟨rs,t,i,b,len,arg⟩ := rows n
  rw [← Nat.add_assoc,← len]
  exact drain_instance b arg

theorem drain_gap (h : Numeric f) :
    ∃ c, ∀ n : Nat, ∃ t, DrainInstance t (n+c) ∧
      ∀ p : GroundTree, Affordable p (f (n+c+36)) → c+36 ≤ n → ¬p.proves t := by
  obtain ⟨c,build⟩ := drain_family (numeric_envelope h)
  refine ⟨c,fun n => ⟨_,build n,?_⟩⟩
  intro p budget le proves
  have bound := adaptive_lower budget proves
  rw [width_units,Nat.add_assoc] at bound
  have small (i : Nat) : adaptiveCapacity i ≤ 2^i := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.pow_le_pow_right (by decide) (Nat.le_succ i)
  exact Nat.not_succ_le_self _ (Nat.le_trans bound (Nat.le_trans (small _) (envelope_dominates f le)))

end OathKernel
