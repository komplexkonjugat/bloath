import OathKernel.Dependent.Quotation

/- Read a sequent from a checked frame. Predicate zero denotes the closed
   declaration judgment. Each other predicate is equality to the actual
   operand at that particular position. This interpretation is possible
   because the proof graph theorem holds for *every* assignment of providers. -/
namespace OathKernel.Dependent
open GraphCheck

set_option backward.match.sparseCases false
set_option maxHeartbeats 1000000

def Atom (t : Table) (i k : Nat) (a : Oath.Term) :=
  ∀ η d, Model η t d → ∀ ρ, (d i ρ).2 ↔ η k (term a)

def atom {t : Table} (ns : Numbers t) (i k : Nat) (a : Oath.Term) : Oath.Run (PLift (Atom t i k a)) := do
  match h : hd t i with
  | .atom x j =>
    if eq : j = k then
      let u ← encodesTerm ns a x
      return ⟨by
        intro η d m ρ
        rw [m.atHead h,meaning,u.down η d m ρ,eq]⟩
    failure
  | _ => failure

def Positioned (η : Relations) (k : Nat) (cs : Cuts) :=
  ∀ i p, nth cs i = some p → ∀ v, η (k+i) v ↔ term p.1 = v

def Spine (t : Table) (out k a f : Nat) (cs : Cuts) :=
  ∀ η d, Model η t d → Positioned η k cs → ∀ ρ,
    (d a ρ).2 ∧ ((Joined cs → (d out ρ).2) → (d f ρ).2)

private theorem head_cut {t out k a f b g p cs}
    (arrow : hd t f = .imp b g) (arg : Atom t b k p.2)
    (rest : ∀ η d, Model η t d → Positioned η k (p :: cs) → ∀ ρ,
      (d a ρ).2 ∧ ((Joined cs → (d out ρ).2) → (d g ρ).2)) :
    Spine t out k a f (p :: cs) := by
  intro η d m pos ρ
  obtain ⟨left,right⟩ := rest η d m pos ρ
  refine ⟨left,fun close => ?_⟩
  rw [m.atHead arrow]
  change (d b ρ).2 → (d g ρ).2
  intro x
  have eq := term_injective ((pos 0 p rfl _).mp ((arg η d m ρ).mp x))
  apply right
  intro tail
  apply close
  intro q h
  rcases List.mem_cons.mp h with rfl | mem
  · exact eq
  exact tail q mem

def spine {t : Table} (ns : Numbers t) (out : Nat) :
    (k a f : Nat) → (cs : Cuts) → Oath.Run (PLift (Spine t out k a f cs))
  | _,_,_,[] => failure
  | k,a,f,p :: ps => do
    Oath.tick
    match arrow : hd t f with
    | .imp b g =>
      let arg ← atom ns b k p.2
      match tailEq : ps with
      | [] =>
        if eq : g = out then
          let haveArg ← atom ns a k p.1
          return ⟨by
            subst ps
            apply head_cut arrow arg.down
            intro η d m pos ρ
            refine ⟨(haveArg.down η d m ρ).mpr ((pos 0 p rfl _).mpr rfl),?_⟩
            rw [eq]
            exact fun h => h (by simp [Joined])⟩
        failure
      | q :: qs =>
        match pair : hd t a with
        | .conj x y =>
          let haveArg ← atom ns x k p.1
          let tail ← spine ns out (k+1) y g (q :: qs)
          return ⟨by
            subst ps
            apply head_cut arrow arg.down
            intro η d m pos ρ
            have next : Positioned η (k+1) (q :: qs) := by
              intro i u h
              rw [Nat.add_assoc,Nat.add_comm 1 i]
              exact pos (i+1) u h
            obtain ⟨left,right⟩ := tail.down η d m next ρ
            rw [m.atHead pair]
            exact ⟨⟨(haveArg.down η d m ρ).mpr ((pos 0 p rfl _).mpr rfl),left⟩,right⟩⟩
        | _ => failure
    | _ => failure

def world (P : Prop) (cs : Cuts) : Relations
  | 0,_ => P
  | k+1,x => ∃ p, nth cs k = some p ∧ term p.1 = x

theorem world_pos (P : Prop) (cs : Cuts) : Positioned (world P cs) 1 cs := by
  intro i p get v
  rw [Nat.add_comm]
  simp [world,get]

def discharge {P : Prop} (c : Pending P) (name : String) (visible : Bool) (A body : Oath.Term)
    (x : Vertex) (ok : Local x) :
    Oath.Run (PLift P) := do
  let s := x.req
  if empty : s.grants = #[] then
    let ns ← numbers s.nodes
    let _ ← encodesSubject ns name visible A body s.subject
    if out : hd s.nodes s.observation = .atom s.subject 0 then
      match h : hd s.nodes s.domain with
      | .conj a f =>
        let body ← spine ns s.observation 1 a f c.cuts
        return ⟨by
          let η := world P c.cuts
          let ρ := plain (fun _ => .nil)
          obtain ⟨d,m⟩ := (load_total ok.loaded).2 η
          have req : Requires d s.grants x.used := by rw [empty]; simp [Requires]
          have ent := ok.checked.entails η d m req ρ
          obtain ⟨left,right⟩ := body.down η d m (world_pos P c.cuts) ρ
          have obs : (d s.observation ρ).2 ↔ P := by rw [m.atHead out]; rfl
          apply obs.mp
          apply ent
          rw [m.atHead h]
          exact ⟨left,right (fun joined => obs.mpr (c.close joined))⟩⟩
      | _ => failure
    else failure
  else failure

end OathKernel.Dependent
