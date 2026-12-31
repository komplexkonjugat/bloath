import OathKernel.Nesting

/- A matching family: project a provider atom from its conjunction with
   any conjunction of private probes. Unused permissions are permitted.
   The lower bound ranges over all ways of proving the two fixed pins. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 900000

inductive ProbeBody (t : Table) : Nat → Prop where
  | test {p x i} : hd t p = .probe x i → ProbeBody t p
  | pair {p x y} : hd t p = .conj x y → ProbeBody t x → ProbeBody t y → ProbeBody t p

variable {pin cert : Bytes} {t v : Table} {rs : List Row} {f : Nat → Nat} {pol : Bool}
    {a b c h n s z i j k l : Nat} {g : Grants} {p : Head} {ω : Relations} {d : Den}

def allPresent : Env := (fun _ => .nil,fun _ _ => True)

theorem ProbeBody.mono (u : ProbeBody t c) (read : readNodes t rs = some (v,[])) :
    ProbeBody v c := by
  induction u with
  | test e => exact .test (head_mono read e)
  | pair e _ _ x y => exact .pair (head_mono read e) x y

theorem ProbeBody.holds (u : ProbeBody t c) (e : Varies f k pol t v) (m : Model ω v d) :
    (d c allPresent).2 := by
  induction u with
  | test a => rw [m.atHead (e.atHead a)]; exact True.intro
  | pair a _ _ l r => rw [m.atHead (e.atHead a)]; exact And.intro l r

structure ProjectionCase (t : Table) (a b : Nat) : Prop where
  form : ∃ c x l, hd t a = .conj b c ∧ hd t b = .atom x l ∧ ProbeBody t c

theorem ProjectionCase.mono (p : ProjectionCase t a b) (read : readNodes t rs = some (v,[])) :
    ProjectionCase v a b := by
  obtain ⟨c,x,l,w,q,y⟩ := p.form
  exact ⟨_,_,_,head_mono read w,head_mono read q,y.mono read⟩

theorem ProjectionCase.target (p : ProjectionCase t a b) : formula t b = true := by
  obtain ⟨_,_,_,_,q,_⟩ := p.form
  rw [formula,q]

theorem ProjectionCase.left (p : ProjectionCase t a b) (u : Binders t a b h n)
    (num : Numbered t f) (lt : k < n) : Affected t f false k a h := by
  obtain ⟨c,x,l,w,q,y⟩ := p.form
  refine ⟨fun _ _ => True,?_⟩
  intro v d e m proof
  have src : (d a allPresent).2 := by
    rw [m.atHead (e.atHead w)]
    refine And.intro ?_ (y.holds e m)
    rw [m.atHead (e.atHead q)]
    exact True.intro
  have bad := (u.varied num (num.atHead w) lt e m _).mp (proof _ src)
  contradiction

theorem ProjectionCase.right (p : ProjectionCase t a b) (u : Binders t a b h n)
    (num : Numbered t f) (lt : k < n) : Affected t f true k h b := by
  obtain ⟨c,x,l,w,q,y⟩ := p.form
  refine ⟨fun _ _ => False,?_⟩
  intro v d e m proof
  have bad := proof allPresent ((u.varied num (num.atHead w) lt e m _).mpr rfl)
  rw [m.atHead (e.atHead q)] at bad
  exact bad

theorem ProjectionCase.direct (p : ProjectionCase t a b) (size : t.size ≤ cap) :
    Derives t g a b 0 1 := by
  obtain ⟨c,x,l,w,q,y⟩ := p.form
  have src : formula t a = true := by rw [formula,w]
  have dst := p.target
  let ps : List Row := [{op := 39,a := a,b := b},closeRow 0]
  have sm : Small ps := by
    intro r e
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> simp [Row.small,closeRow,index_word src size,index_word dst size]
  have ok : verify (goal t g a b 0) ps = some 0 := by
    simp [verify,ps,goal,readNodes,submit,infer,nullary,src,dst,w,closeRow,finish]
  obtain ⟨m,d,x⟩ := log_of_verify sm ok
  rw [show m = 1 from Nat.succ.inj x.symm] at d
  exact d

def Shortest (pin : Bytes) (req : Request) (n : Nat) :=
  (∃ cert, Accepted pin cert req 0 n) ∧
    ∀ cert m, Accepted pin cert req 0 m → n ≤ m

theorem tight_hiding (p : ProjectionCase t a b) (u : Binders t a b h n)
    (req : request pin = some (goal t g a b s))
    (fit : (goal t g a b s).rows + (n+2) ≤ cap) :
    Shortest pin (goal t g a b s) 1 ∧
    ∃ l r, Shortest l (goal t g a h s) (n+1) ∧ Shortest r (goal t g h b s) (n+1) ∧
      l.length = pin.length ∧ r.length = pin.length := by
  have bound : t.size ≤ cap := Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_right ..))
    (Nat.le_trans (Nat.le_add_right ..) fit)
  have room : (goal t g a b s).rows + (1+1) ≤ cap :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left ..) _) fit
  obtain ⟨q,d⟩ := (p.direct (g := g) bound).pack req room
  obtain ⟨l,r,certL,certR,L,R,e,z,_⟩ := nested_bytes d u (by rw [Nat.add_comm 1 n]; exact fit)
  rw [Nat.add_comm 1 n] at R
  refine ⟨⟨⟨_,d⟩,fun _ _ a => a.proof.positive⟩,l,r,⟨⟨_,L⟩,?_⟩,⟨⟨_,R⟩,?_⟩,e,z⟩
  · intro cert m h
    apply h.proof.lower (pol := false) h.subject
    intro v ds f read num k lt
    exact (p.mono read).left (u.mono p.target read) num lt
  intro cert m h
  apply h.proof.lower (pol := true) h.subject
  intro v ds f read num k lt
  exact (p.mono read).right (u.mono p.target read) num lt

end OathKernel
