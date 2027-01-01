import OathKernel.FanTree

/- A relay is a segment of a path. Unused vertices do not advance it.
   All the paths below refer to the same list of client frames. -/
namespace OathKernel.Fan

set_option backward.match.sparseCases false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev Blocks := List (Bytes × Bytes)
def source : Exported := ⟨1,0,56,0⟩
def produced (c : Grant) : Exported := ⟨c.identity,0,c.statement,0⟩
def Relay (t : Table) (prev : List Exported) (i : Nat) (rs : Blocks) (out : List Exported)
    (j n : Nat) (path : List Call) :=
  ∀ ss last k answer tail, ClientPath t #[] out j ss last k answer tail →
    ClientPath t #[] prev i (rs++ss) last (n+k) answer (path++tail)

variable {t : Table} {g h : Grants} {b y x i j k l n z w : Nat} {ps rs ss : Blocks}
    {prev out last : List Exported} {c : Grant} {path tail : List Call} {pin cert : Bytes}

theorem Relay.trans (a : Relay t prev i rs out j n path) (b : Relay t out j ss last l k tail) :
    Relay t prev i (rs++ss) last l (n+k) (path++tail) := by
  intro _ _ _ _ _ next
  rw [List.append_assoc,Nat.add_assoc,List.append_assoc]
  exact a _ _ _ _ _ (b _ _ _ _ _ next)

theorem Relay.skip (a : Frame t clientGrant b (single 0) 3 2 pin cert)
    (wire : Wired t #[] clientGrant prev solved) (i : Nat) :
    Relay t prev i [(pin,cert)] (⟨1,0,b,0⟩ :: prev) (i+1) 2 [] := by
  intro ss last k answer tail next
  have p := ClientPath.skip (ds := []) (parent := i) (rest := ss) (out := last) (n := k)
    (answer := answer) (path := tail) a.1 rfl wire
  rw [discharged,a.2] at p
  exact p next

theorem Relay.use (a : Frame t clientGrant b (single 0) 3 2 pin cert)
    (wire : Wired t #[] clientGrant prev solved) (pos : position prev i = some source) :
    Relay t prev i [(pin,cert)] (⟨1,0,b,0⟩ :: prev) 0 2 [⟨pin,cert,0,i,⟨56,1⟩⟩] := by
  intro ss last k answer tail next
  have p := ClientPath.use (ds := []) (parent := i) (rest := ss) (out := last) (n := k)
    (answer := answer) (path := tail) (slot := 0) (port := ⟨56,1⟩)
    (top := 0) (mask := 0) a.1 rfl wire (by rw [hit_single (by decide : 0 < 64)]; rfl)
    rfl rfl pos
  rw [discharged,a.2] at p
  exact p next

theorem wireClient (ctx : Context t) (pos : position prev i = some source) :
    Wired t #[] clientGrant prev solved := by
  intro j c e
  cases j with
  | zero =>
    cases e
    exact ⟨ctx.top,position_mem pos⟩
  | succ j =>
    exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ
      (Array.getElem?_eq_some_iff.mp e).1))

structure Branches (t : Table) (g : Grants) (n : Nat) (rs : Blocks) (out : List Exported) : Prop where
  count : rs.length = n+1
  service : position out (n+1) = some source
  skip : Relay t [source] 0 rs out (n+1) ((n+1)*2) []
  active : ∀ (i : Nat) c, g[i]? = some c → ∃ j : Nat, ∃ call, position out j = some (produced c) ∧
    Relay t [source] 0 rs out j ((n+1)*2) [call]

theorem TreeOf.branches (tree : TreeOf t g b n) (ctx : Context t) :
    ∃ rs out, Branches t g n rs out := by
  induction tree with
  | @first x e _ head =>
    obtain ⟨pin,cert,ok⟩ := client ctx head
    have pos : position [source] 0 = some source := rfl
    have wire := wireClient ctx pos
    refine ⟨[(pin,cert)],⟨1,0,e,0⟩::[source],rfl,rfl,.skip ok wire 0,?_⟩
    intro i c h
    cases i with
    | zero =>
      cases h
      exact ⟨0,_,rfl,.use ok wire pos⟩
    | succ i =>
      exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ
        (Array.getElem?_eq_some_iff.mp h).1))
  | @more g x n a e b prev _ head _ ih =>
    obtain ⟨rs,out,prior⟩ := ih
    obtain ⟨pin,cert,ok⟩ := client ctx head
    have wire := wireClient ctx prior.service
    refine ⟨rs++[(pin,cert)],⟨1,0,e,0⟩::out,?_,prior.service,?_,?_⟩
    · rw [List.length_append,prior.count]; rfl
    · rw [Nat.succ_mul (n+1)]
      exact prior.skip.trans (.skip ok wire _)
    intro i c h
    rw [Nat.succ_mul (n+1)]
    have size := (Array.getElem?_eq_some_iff.mp h).1
    rw [Array.size_push] at size
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ size) with l | rfl
    · rw [Array.getElem?_push_lt l,← Array.getElem?_eq_getElem l] at h
      obtain ⟨j,call,v,relay⟩ := prior.active i c h
      exact ⟨j+1,call,v,relay.trans (.skip ok wire _)⟩
    rw [Array.getElem?_push_size] at h
    cases h
    exact ⟨0,_,rfl,prior.skip.trans (.use ok wire prior.service)⟩

theorem Branches.wire (a : Branches t g n rs out) (ctx : Context t) : Wired t #[] g out solved := by
  intro i c e
  obtain ⟨j,_,pos,_⟩ := a.active i c e
  exact ⟨ctx.top,position_mem pos⟩

def AllCalled (t : Table) (g : Grants) (n b : Nat) (rs : Blocks) (out : List Exported) :=
  rs.length = n+2 ∧
  ∀ i, i ≤ n → ∃ c first, ∃ last : Call, g[i]? = some c ∧ last.slot = i ∧ last.port = c ∧
    ClientPath t #[] [source] 0 rs out ((n+1)*2+n) ⟨1,0,b,0⟩ [first,last]

theorem TreeOf.calls (tree : TreeOf t g b n) (ctx : Context t) (lim : n < 64) :
    ∃ rs out, AllCalled t g n b rs out := by
  obtain ⟨rs,out,prior⟩ := tree.branches ctx
  obtain ⟨pin,cert,z,frame,uses⟩ := tree.collector ctx lim
  refine ⟨rs++[(pin,cert)],⟨1,0,b,0⟩ :: out,?_,?_⟩
  · rw [List.length_append,prior.count]; rfl
  intro i le
  have lt : i < g.size := by rw [tree.size]; exact Nat.lt_succ_of_le le
  have e := Array.getElem?_eq_getElem lt
  obtain ⟨j,call,pos,relay⟩ := prior.active _ _ e
  let c : Call := ⟨pin,cert,i,j,g[i]⟩
  refine ⟨_,call,c,e,rfl,rfl,?_⟩
  apply relay [(pin,cert)] _ n _ [c]
  have p := ClientPath.use (ds := []) (parent := j) (rest := []) (n := 0)
    (out := ⟨1,0,b,0⟩ :: out) (answer := ⟨1,0,b,0⟩) (path := [])
    (top := 0) (mask := 0) frame.1 rfl (prior.wire ctx) (uses _ le) e rfl pos
  rw [discharged,frame.2] at p
  exact p (.nil rfl)

end OathKernel.Fan
