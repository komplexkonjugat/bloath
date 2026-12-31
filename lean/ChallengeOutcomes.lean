import OathKernel.Outcomes

open OathKernel
namespace Paper

theorem checked_repair : ∀ x y d s : Tree,
    ∃ a b, original x y d s = record a ∧ repaired x y d s = record b ∧ Repair a b :=
  @OathKernel.checked_repair

theorem mixed_trap : ∃ s t : List Unit → Exit → Prop,
    (∀ w a, t w a → ∃ b, s w b ∧ Repair b a) ∧ ¬PreservesDefined s t :=
  @OathKernel.mixed_trap

theorem checked_guard : ∀ t d s : Tree,
    slowPath t d s = (flag t).select (fastPath d s) (slowPath t d s) :=
  @OathKernel.checked_guard

theorem checked_frame : ∀ pre middle post a b : Tree,
    let heap := Tree.fork pre (.fork middle post)
    storeLeft a (storeRight b heap) = storeRight b (storeLeft a heap) ∧
    storeRight b (storeLeft a heap) = .fork pre (.fork (.fork a b) post) :=
  @OathKernel.checked_frame

theorem quiet32_refines : ∀ o : Tree, PositivePair 8 22 o → Wide 8 22 o :=
  @OathKernel.quiet32_refines

theorem quiet64_refines : ∀ o : Tree, PositivePair 11 51 o → Wide 11 51 o :=
  @OathKernel.quiet64_refines

theorem binary_reads : ∀ a b : Nat,
    (Reads 8 22 a b ↔ Produced 0x80000000 0x7fc00000 0x7fc00000 a ∧ a = b) ∧
    (Reads 11 51 a b ↔ Produced 0x8000000000000000 0x7ff8000000000000 0x7ff8000000000000 a ∧ a = b) :=
  @OathKernel.binary_reads

theorem conditions_pass : ∀ {X Y E O : Type} {S : System X E O} {T : System Y E O}
    {C : O → O → Prop} {R : Coupling X Y} {k d : Nat} {x : X} {y : Y},
    Conditions S T C R k d x y → Pass S T C k x y :=
  @OathKernel.conditions_pass

theorem local_grounding : ∀ {E O : Type} {C : O → O → Prop} {k d : Nat}
    {I : Type} {A B : Layer I E O} {D : I → Prop} {b z : Nat} {pin cert : Bytes}
    {V : Relations → I → Coupling A.State B.State} {F T U : Layer I E O}
    {l m n : Nat} {p q r : Support},
    Under p (On D F A Eq l) → Encodes pin (LocalGoal A B D C k d V) →
    run b pin cert = some z → Under q (On D B T Eq m) → Under r (On D T U Eq n) →
    Under (merge (merge (merge p (selects pin z)) q) r) (On D F U C (l*k*m*n)) :=
  @OathKernel.local_grounding

theorem comprehension_freshness :
    (¬∃ R : Predicate, ∀ x, R x ↔ ¬R x) ∧
    ¬∀ R : Predicate, (∃ Q : Predicate, Q .nil) → R .nil :=
  @OathKernel.comprehension_freshness

theorem coupling_pin :
    Encodes (statement (genericHeads.take 57 ++ [{op:=17,a:=0,b:=56,c:=1}]))
      (fun ω => ∃ R : Predicate, ServiceCoupling ω R) :=
  @OathKernel.coupling_pin

end Paper
