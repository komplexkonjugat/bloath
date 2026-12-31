import OathKernel.Kernel

open OathKernel
namespace Paper

theorem sound : ∀ {b z : Nat} {pin cert : Bytes}, run b pin cert = some z →
    ∃ a q, request pin = some a ∧ openProof pin cert = some q ∧ Scoped a ∧
      (∀ ω, ∃ d, Model ω a.nodes d) ∧ Checked a q z := @OathKernel.sound

theorem literal_binding : ∀ {b c z n : Nat} {pin pin' cert : Bytes},
    run b pin cert = some z → run c pin' cert = some n → pin = pin' ∧ z = n :=
  @OathKernel.literal_binding

theorem read_supported : ∀ {ω : Relations} {ps : List Row} {b z : Nat} {pin cert : Bytes},
    decode pin = some ps → run b pin cert = some z → Realizes ω (selects pin z) → Claim ps ω :=
  @OathKernel.read_supported

theorem shared_exact : ∀ {pin : Bytes} {t : Table} {a b h n s : Nat} {g : Grants},
    ProjectionCase t a b → Binders t a b h n → request pin = some (goal t g a b s) →
    (goal t g a b s).rows + (n+1+(n+1)) ≤ cap →
    BothFacts t g a h b 0 0 (n+1+(n+1)) ∧ ∀ k, BothFacts t g a h b 0 0 k → n+1+(n+1) ≤ k :=
  @OathKernel.shared_exact

theorem factor_flat : ∀ {pin cert : Bytes} {t : Table} {g : Grants} {a b z n s i : Nat},
    Accepted pin cert (goal t g a b s) z n → i < 64 → absent t b i →
    (goal t g a b s).rows + (n+6) ≤ cap →
    Factored pin cert t g a b s i z n ∧
    ∃ out, Accepted pin out (goal t g a b s) z (n+5) ∧ out.length = cert.length+65 :=
  @OathKernel.factor_flat

theorem replace_bytes : ∀ {a b k i j z n s : Nat} {t u v : Table} {g : Grants}
    {prev out : List Exported} {ps ds : List Row} {pin : Bytes} {rest : List (Bytes × Bytes)}
    {old new src : Bytes} {x y r : Nat}, ProofGraph t g prev n →
    Accepted src old (goal u #[] a b s) 0 i → Accepted src new (goal u #[] a b s) 0 j →
    readNodes u ds = some (t,[]) → Clients t g (⟨s,a,b,0⟩ :: prev) rest out k →
    ⟨r,x,y,z⟩ ∈ out → request pin = some (goal v g x y r) → Small ps →
    readNodes v ps = some (t,[]) →
    (∀ l, l = i ∨ l = j → (goal v g x y r).rows + (ps.length+(n+l+k)+1) ≤ cap) →
    ∃ p q, Accepted pin p (goal v g x y r) z (ps.length+(n+i+k)) ∧
      Accepted pin q (goal v g x y r) z (ps.length+(n+j+k)) ∧
      p.length + new.length = q.length + old.length := @OathKernel.replace_bytes

theorem replace_bytes_used : ∀ {pin : Bytes} {t u v : Table} {g : Grants}
    {a b k i j z n s : Nat} {ps ds : List Row} {prev out : List Exported}
    {rest : List (Bytes × Bytes)} {path : List Call} {old new src : Bytes}
    {x y r : Nat} {first : Call}, ProofGraph t g prev n →
    Accepted src old (goal u #[] a b s) 0 i → Accepted src new (goal u #[] a b s) 0 j →
    readNodes u ds = some (t,[]) →
    ClientPath t g (⟨s,a,b,0⟩ :: prev) 0 rest out k ⟨r,x,y,z⟩ (first :: path) →
    request pin = some (goal v g x y r) → Small ps → readNodes v ps = some (t,[]) →
    (∀ l, l = i ∨ l = j → (goal v g x y r).rows + (ps.length+(n+l+k)+1) ≤ cap) →
    Demanded rest (first :: path) ∧
    ∃ p q, Accepted pin p (goal v g x y r) z (ps.length+(n+i+k)) ∧
      Accepted pin q (goal v g x y r) z (ps.length+(n+j+k)) ∧
      p.length + new.length = q.length + old.length := @OathKernel.replace_bytes_used

open OathKernel.GrantControl in
theorem grant_control :
    Accepted (statement outer) start goal0 0 1 ∧
    Wired base #[] #[⟨2,0⟩] [⟨0,1,2,0⟩] route ∧
    Accepted (statement inner) (localProof grantRow) goal1 0 2 ∧
    Accepted (statement inner) (localProof reflRow) goal1 0 2 ∧
    (localProof grantRow).length = 110 ∧ (localProof reflRow).length = 110 ∧
    payloadCost route (statement inner) (localProof grantRow) = 1 ∧
    payloadCost route (statement inner) (localProof reflRow) = 2 ∧
    Accepted (statement outer) (flat grantRow) goal0 0 2 ∧
    Accepted (statement outer) (flat reflRow) goal0 0 3 ∧
    (flat grantRow).length = 97 ∧ (flat reflRow).length = 110 := @OathKernel.GrantControl.grant_control

theorem swap : ∀ {src old new : Bytes} {t : Table} {n : Nat},
    Fan.Context t → t.size = 57 → n < 64 → Accepted src old (goal t #[] 0 56 1) 0 562 →
    Accepted src new (goal t #[] 0 56 1) 0 790 →
    Fan.Measurement t old new (n+1) (6+13*(57+Fan.extra n+1+(562+Fan.steps n+1)))
      (6+13*(57+Fan.extra n+1+(790+Fan.steps n+1))) := @OathKernel.Fan.swap

end Paper
