import OathKernel.ProofGraph

/- A checked suffix records the actual pins and certificates of every
   remaining client. Replacement changes a single certificate. Even if
   many clients depend on it, its size difference is paid just once. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

inductive Clients (t : Table) (g : Grants) :
    List Exported → List (Bytes × Bytes) → List Exported → Nat → Prop where
  | nil {prev} : Clients t g prev [] prev 0
  | cons {prev out : List Exported} {n a b s z k : Nat} {u : Table} {h : Grants}
      {pin cert : Bytes} {ds : List Row} {f : ImportMap} {rest : List (Bytes × Bytes)} :
      Accepted pin cert (goal u h a b s) z k →
      readNodes u ds = some (t,[]) → Wired u g h prev f →
      Clients t g (⟨s,a,b,transferred f z⟩ :: prev) rest out n →
      Clients t g prev ((pin,cert) :: rest) out (payloadCost f pin cert+n)

variable {f : ImportMap} {a b k i j w z n s : Nat} {t u v : Table} {h g : Grants}
    {prev out : List Exported} {ps rs ds : List Row} {pin cert : Bytes}
    {rest : List (Bytes × Bytes)}

theorem Clients.attach (clients : Clients t g prev rest out n) (prior : ProofGraph t g prev k) :
    ProofGraph t g out (k+n) := by
  induction clients generalizing k with
  | nil => exact prior
  | cons given read links _ ih =>
    rw [← Nat.add_assoc]
    exact ih (.step prior given read links)

theorem transferred_zero (f : ImportMap) : transferred f 0 = 0 :=
  (transferred_exact f 0).unique (.zero f) (bits_lt ..) (by decide)

theorem payload_closed (given : Accepted pin cert (goal u #[] a b s) z k)
    (f : ImportMap) : payloadCost f pin cert = k := by
  obtain ⟨ds,rs,t,book,j,_,small,_,log,_,cost,len⟩ := given.payload f
  have ordinary {b : Book} (ok : rs.foldlM (submit t #[]) b = some book) :
      bill f rs = rs.length := by
    clear log cost len small
    induction rs generalizing b with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldlM_cons] at ok
      cases e : submit t #[] b r with
      | none => rw [e] at ok; contradiction
      | some mid =>
        rw [e] at ok
        have tag : charge f r = 1 := by
          by_cases ans : r.op = 31
          · simp [submit,ans,plugStep] at e
          by_cases grant : r.op = 32
          · simp [submit,grant,infer] at e
          rw [charge,ite_eq_right ans,ite_eq_right grant]
        rw [bill,tag,ih (b := mid) ok,List.length_cons,Nat.one_add]
  rw [cost,ordinary log,len]

theorem replace_bytes {old new src : Bytes} {x y r : Nat}
    (prior : ProofGraph t g prev n)
    (before : Accepted src old (goal u #[] a b s) 0 i)
    (after : Accepted src new (goal u #[] a b s) 0 j)
    (extra : readNodes u ds = some (t,[]))
    (clients : Clients t g (⟨s,a,b,0⟩ :: prev) rest out k)
    (answer : ⟨r,x,y,z⟩ ∈ out)
    (req : request pin = some (goal v g x y r)) (small : Small ps)
    (read : readNodes v ps = some (t,[]))
    (fits : ∀ l, l = i ∨ l = j → (goal v g x y r).rows + (ps.length+(n+l+k)+1) ≤ cap) :
    ∃ p q, Accepted pin p (goal v g x y r) z (ps.length+(n+i+k)) ∧
      Accepted pin q (goal v g x y r) z (ps.length+(n+j+k)) ∧
      p.length+new.length = q.length+old.length := by
  have put {proof : Bytes} {l : Nat} (ok : Accepted src proof (goal u #[] a b s) 0 l)
      (lim : l = i ∨ l = j) :
      ∃ cert, Accepted pin cert (goal v g x y r) z (ps.length+(n+l+k)) := by
    let f : ImportMap := fun _ => .external 0
    have ports : Wired u g #[] prev f := by simp [Wired]
    have net := ProofGraph.step prior ok extra ports
    rw [transferred_zero,payload_closed ok] at net
    obtain ⟨c,h,_⟩ := graph_bytes (clients.attach net) answer req small read (fits l lim)
    exact ⟨c,h⟩
  obtain ⟨p,hp⟩ := put before (.inl rfl)
  obtain ⟨q,hq⟩ := put after (.inr rfl)
  refine ⟨p,q,hp,hq,?_⟩
  rw [hp.bytes,hq.bytes,before.bytes,after.bytes]
  simp only [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end OathKernel
