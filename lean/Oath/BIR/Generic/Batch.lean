import Oath.BIR.Generic.Decode
import Oath.BIR.Generic.Elimination

/- A request names the original definition, physical frame, instruction,
   operands, origin and every half-open field. The reader recovers those
   facts again. The byte comparison covers the entire envelope, including
   metadata that is immaterial to execution. -/
namespace Oath.BIR.Generic.Batch
open V31
set_option backward.match.sparseCases false

structure Request where
  site : Site
  frame : Nat
  check : Check
  origin : Origin
  fields : List Wire.Span

def sites (rs : List Request) := rs.map Request.site
def offsets (rs : List Request) := rs.flatMap fun r => r.fields.map Wire.Span.first

def Coordinates (r : Request) (f : V31.Range) (i : Instruction) (size : Nat) :=
  f.id = r.site.definition ∧ i.frame = r.frame ∧ f.first ≤ i.first ∧ i.first < i.stop ∧
  i.stop ≤ f.stop ∧ f.stop ≤ size ∧ i.action = .guard r.check .checked ∧
  i.origin = r.origin ∧ i.fields = r.fields ∧ r.fields.map Wire.Span.role = r.check.roles ∧
  r.fields.Pairwise (fun a b => a.stop ≤ b.first)

def Mark (r : Request) (i : Instruction) (src dst : List Nat) (s : Wire.Span) :=
  i.first ≤ s.first ∧ s.stop = s.first+1 ∧ s.stop ≤ i.stop ∧
  nth src s.first = some r.check.tags.1 ∧ nth dst s.first = some r.check.tags.2

instance (r f i n) : Decidable (Coordinates r f i n) := by unfold Coordinates; infer_instance
instance (r i src dst s) : Decidable (Mark r i src dst s) := by unfold Mark; infer_instance

def recover (p : Image) (src dst : List Nat) (r : Request) :=
  (nth p.frames r.frame).any fun f =>
    (fetch p.code r.site).any fun i =>
      decide (Coordinates r f i src.length) && r.fields.all fun s => decide (Mark r i src dst s)

def Located (p : Image) (src dst : List Nat) (r : Request) :=
  ∃ f i, nth p.frames r.frame = some f ∧ fetch p.code r.site = some i ∧
    Coordinates r f i src.length ∧ ∀ s ∈ r.fields, Mark r i src dst s

theorem recovered (ok : recover p src dst r = true) : Located p src dst r := by
  obtain ⟨f,hf,h⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨i,hi,h⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨f,i,hf,hi,of_decide_eq_true a,fun s mem => of_decide_eq_true (List.all_eq_true.mp b s mem)⟩

def scan (allowed : List Nat) : Nat → List Nat → List Nat → Bool
  | _,[],[] => true
  | k,a::src,b::dst =>
    (decide (a = b) || allowed.any (fun n => decide (n = k))) && scan allowed (k+1) src dst
  | _,_,_ => false

theorem scanned {start : Nat} (h : scan xs start src dst = true) :
    src.length = dst.length ∧ ∀ k, start+k ∉ xs → nth src k = nth dst k := by
  induction src generalizing start dst with
  | nil =>
    cases dst with
    | nil => exact ⟨rfl,fun _ _ => rfl⟩
    | cons => contradiction
  | cons a src ih =>
    cases dst with
    | nil => contradiction
    | cons b dst =>
      obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨len,elsewhere⟩ := ih rest
      refine ⟨congrArg Nat.succ len,?_⟩
      intro k other
      cases k with
      | zero =>
        rcases Bool.or_eq_true_iff.mp here with eq | inside
        · rw [of_decide_eq_true eq]; rfl
        · obtain ⟨j,mem,e⟩ := List.any_eq_true.mp inside
          exact False.elim (other (of_decide_eq_true e ▸ mem))
      | succ k =>
        exact elsewhere k (by rw [Nat.succ_add]; exact other)

def distinct (rs : List Request) :=
  (sites rs).Pairwise (· ≠ ·) ∧ (offsets rs).Pairwise (· ≠ ·)

instance (rs) : Decidable (distinct rs) := by unfold distinct; infer_instance

def candidate (p : Image) (rs : List Request) :=
  {p with code := rewrite p.code (sites rs)}

def validate (rs : List Request) (src dst : List Nat) : Bool :=
  (V31.decode src).any fun p =>
    decide (distinct rs) && rs.all (recover p src dst) && scan (offsets rs) 0 src dst &&
      decide (V31.decode dst = some (candidate p rs))

structure Exact (p : Image) (rs : List Request) (src dst : List Nat) : Prop where
  disjoint : distinct rs
  located : ∀ r ∈ rs, Located p src dst r
  length : src.length = dst.length
  elsewhere : ∀ k, k ∉ offsets rs → nth src k = nth dst k

theorem validated (h : validate rs src dst = true) :
    ∃ p, V31.decode src = some p ∧ V31.decode dst = some (candidate p rs) ∧ Exact p rs src dst := by
  obtain ⟨p,hp,h⟩ := (Option.any_eq_true ..).mp h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨disjoint,aligned⟩,literal⟩,image⟩ := h
  obtain ⟨len,other⟩ := scanned literal
  exact ⟨p,hp,image,disjoint,fun r m => recovered (aligned r m),len,
    fun k outside => other k (by rw [Nat.zero_add]; exact outside)⟩

theorem Exact.changed (h : Exact p rs src dst) (mem : r ∈ rs) :
    ∀ s ∈ r.fields, nth src s.first ≠ nth dst s.first := by
  obtain ⟨_,_,_,_,_,marks⟩ := h.located r mem
  intro s hs
  obtain ⟨_,_,_,a,b⟩ := marks s hs
  rw [a,b]
  cases r.check with
  | arithmetic _ _ op _ _ => cases op <;> simp [Check.tags,Arithmetic.tags]
  | _ => simp [Check.tags]

-- For a single buffer edit the mode is the only changing byte. In
-- particular the place, index, ownership, origin and take flag survive.
theorem Exact.buffer (h : Exact p [r] src dst)
    (kind : r.check matches .bufGet .. | .bufSet ..) :
    ∃ k, r.fields = [⟨k,k+1,.bounds⟩] ∧ nth src k = some 0 ∧ nth dst k = some 1 ∧
      ∀ j, j ≠ k → nth src j = nth dst j := by
  obtain ⟨_,_,_,_,coords,marks⟩ := h.located r (.head _)
  have roles : r.check.roles = [.bounds] := by
    cases e : r.check <;> simp [e,Check.roles] at kind ⊢
  obtain ⟨_,_,_,_,_,_,_,_,_,fields,_⟩ := coords
  obtain ⟨s,hs,hr⟩ := List.map_eq_singleton_iff.mp (fields.trans roles)
  obtain ⟨_,stop,_,before,after⟩ := marks s (by rw [hs]; exact .head _)
  have tags : r.check.tags = (0,1) := by
    cases e : r.check <;> simp [e,Check.tags] at kind ⊢
  rw [tags] at before after
  refine ⟨s.first,?_,before,after,fun j ne => h.elsewhere j ?_⟩
  · rw [hs,← stop,← hr]
  · simp [offsets,hs,ne]

theorem scan_permute {xs ys : List Nat} (order : xs.Perm ys) (k : Nat) (src dst : List Nat) :
    scan xs k src dst = scan ys k src dst := by
  induction src generalizing k dst with
  | nil => cases dst <;> rfl
  | cons a tail ih =>
    cases dst with
    | nil => rfl
    | cons b more => simp only [scan,order.any_eq,ih]

theorem permute {rs ts : List Request} (order : rs.Perm ts) (src dst : List Nat) :
    validate rs src dst = validate ts src dst := by
  have ks : (sites rs).Perm (sites ts) := order.map _
  have os : (offsets rs).Perm (offsets ts) := order.flatMap_right _
  have same (p : Image) : candidate p rs = candidate p ts := by
    unfold candidate
    rw [same_set p.code (fun _ => ks.mem_iff)]
  have disjoint : distinct rs ↔ distinct ts := and_congr ks.nodup_iff os.nodup_iff
  unfold validate
  cases V31.decode src with
  | none => rfl
  | some p => simp only [Option.any_some,disjoint,order.all_eq,scan_permute os,same]

def Authorized (p : Code) (rs : List Request) (entry : Config) :=
  ∀ r ∈ rs, ∀ s w, ReachableAt p entry r.site s w → Precondition r.check s w.memory

theorem Exact.safe (h : Exact p rs src dst) (auth : Authorized p.code rs entry) :
    Safe p.code (sites rs) entry := by
  intro k mem s w visit i c hit op
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,j,_,hj,coords,_⟩ := h.located r hr
  have original := coords.2.2.2.2.2.2.1
  cases Option.some.inj (hj.symm.trans hit)
  have eq := Action.guard.inj (op.symm.trans original)
  rw [eq.1]
  exact auth r hr s w visit

theorem sound (h : validate rs src dst = true)
    (auth : ∀ p, V31.decode src = some p → Authorized p.code rs entry) :
    ∃ p q, V31.decode src = some p ∧ V31.decode dst = some q ∧ Exact p rs src dst ∧
      q = candidate p rs ∧ Equivalent p.code q.code entry := by
  obtain ⟨p,hp,hq,exact⟩ := validated h
  exact ⟨p,_,hp,hq,exact,rfl,simultaneous (exact.safe (auth p hp))⟩

end Oath.BIR.Generic.Batch
