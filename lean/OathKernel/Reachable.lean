import OathKernel.Replacement
import OathKernel.Position

/- A witness follows one particular occurrence of an export. Positions
   are counted from the head of the reverse list of earlier vertices.
   The proof takes caller edges only at grants in the selected derivation.
   A closed result after linking can therefore have a nonempty route. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

structure Call where
  pin : Bytes
  cert : Bytes
  slot : Nat
  parent : Nat
  port : Grant

def Call.traced (c : Call) :=
  ∃ req proof t steps answer, request c.pin = some req ∧ openProof c.pin c.cert = some proof ∧
    req.grants[c.slot]? = some c.port ∧
    readNodes req.nodes proof = some (t,steps ++ [answer]) ∧ answer.op = 31 ∧
    follows (steps.foldl traceStep #[]) answer.a c.slot

variable {pin cert : Bytes} {t u v : Table} {h g : Grants}
    {a b k i j w z n s slot parent : Nat} {ps ds : List Row} {port : Grant}
    {prev out : List Exported} {rest : List (Bytes × Bytes)} {path : List Call}
    {answer : Exported}

theorem Accepted.traced (ok : Accepted pin cert (goal u h a b s) z k)
    (used : hit z slot) (loaded : h[slot]? = some port) (parent : Nat) :
    Call.traced ⟨pin,cert,slot,parent,port⟩ := by
  obtain ⟨req,proof,eq,op,_,_,valid⟩ := sound ok.pass
  rw [ok.subject] at eq
  cases eq
  obtain ⟨nodes,_,last,steps,read,rfl,tag,paths⟩ := valid.exactPaths
  exact ⟨_,proof,nodes,steps,last,ok.subject,op,loaded,read,tag,(paths _).mp used⟩

inductive ClientPath (t : Table) (g : Grants) :
    List Exported → Nat → List (Bytes × Bytes) → List Exported → Nat → Exported → List Call → Prop where
  | nil {prev : List Exported} {parent : Nat} {answer : Exported} :
      position prev parent = some answer → ClientPath t g prev parent [] prev 0 answer []
  | skip {prev out : List Exported} {parent n a b s z k : Nat} {u : Table} {h : Grants}
      {pin cert : Bytes} {ds : List Row} {f : ImportMap} {rest : List (Bytes × Bytes)}
      {answer : Exported} {path : List Call} :
      Accepted pin cert (goal u h a b s) z k →
      readNodes u ds = some (t,[]) → Wired u g h prev f →
      ClientPath t g (⟨s,a,b,transferred f z⟩ :: prev) (parent+1) rest out n answer path →
      ClientPath t g prev parent ((pin,cert) :: rest) out (payloadCost f pin cert+n) answer path
  | use {prev out : List Exported} {parent slot top mask n a b s z k : Nat}
      {u : Table} {h : Grants} {port : Grant} {pin cert : Bytes} {ds : List Row} {f : ImportMap}
      {rest : List (Bytes × Bytes)} {answer : Exported} {path : List Call} :
      Accepted pin cert (goal u h a b s) z k →
      readNodes u ds = some (t,[]) → Wired u g h prev f →
      hit z slot = true → h[slot]? = some port → f slot = .proved top mask →
      position prev parent = some ⟨port.identity,top,port.statement,mask⟩ →
      ClientPath t g (⟨s,a,b,transferred f z⟩ :: prev) 0 rest out n answer path →
      ClientPath t g prev parent ((pin,cert) :: rest) out (payloadCost f pin cert+n) answer
        (⟨pin,cert,slot,parent,port⟩ :: path)

theorem ClientPath.erase (p : ClientPath t g prev parent rest out k answer path) :
    Clients t g prev rest out k ∧ answer ∈ out := by
  induction p with
  | nil e => exact ⟨.nil,position_mem e⟩
  | skip ok ext link _ ih | use ok ext link _ _ _ _ _ ih =>
    exact ⟨.cons ok ext link ih.1,ih.2⟩

def Demanded (rest : List (Bytes × Bytes)) (path : List Call) :=
  (path.map fun c => (c.pin,c.cert)).Sublist rest ∧ ∀ c ∈ path, c.traced

theorem ClientPath.demanded (p : ClientPath t g prev parent rest out k answer path) :
    Demanded rest path := by
  induction p with
  | nil => exact ⟨.slnil,fun _ e => by contradiction⟩
  | skip _ _ _ _ ih => exact ⟨.cons _ ih.1,ih.2⟩
  | use ok _ _ used loaded _ _ _ ih =>
    refine ⟨.cons_cons _ ih.1,fun c e => ?_⟩
    rcases List.mem_cons.mp e with rfl|e
    · exact ok.traced used loaded _
    exact ih.2 c e

theorem replace_bytes_used {old new src : Bytes} {x y r : Nat} {first : Call}
    (prior : ProofGraph t g prev n)
    (before : Accepted src old (goal u #[] a b s) 0 i)
    (after : Accepted src new (goal u #[] a b s) 0 j)
    (extra : readNodes u ds = some (t,[]))
    (use : ClientPath t g (⟨s,a,b,0⟩ :: prev) 0 rest out k ⟨r,x,y,z⟩ (first :: path))
    (req : request pin = some (goal v g x y r)) (small : Small ps)
    (read : readNodes v ps = some (t,[]))
    (fits : ∀ l, l = i ∨ l = j → (goal v g x y r).rows + (ps.length+(n+l+k)+1) ≤ cap) :
    Demanded rest (first :: path) ∧
    ∃ p q, Accepted pin p (goal v g x y r) z (ps.length+(n+i+k)) ∧
      Accepted pin q (goal v g x y r) z (ps.length+(n+j+k)) ∧
      p.length+new.length = q.length+old.length :=
  ⟨use.demanded,replace_bytes prior before after extra use.erase.1 use.erase.2 req small read fits⟩

end OathKernel
