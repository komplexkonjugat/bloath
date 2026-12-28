import Oath.BIR.Generic.Bounded

/- Rejection is independent of the producer and of the traversal
   allowance. An unavailable packet cannot be completed by selecting
   a reply, and no later return can replace an earlier failure. -/
namespace Oath.BIR.Generic
set_option backward.match.sparseCases false

theorem Roots.unique {a b : Roots} (u : a.matches m = true) (v : b.matches m = true) :
    a.entry = b.entry ∧ a.live = b.live := by
  obtain ⟨entry,live⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp u).2
  obtain ⟨entry',live'⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp v).2
  exact ⟨Option.some.inj (entry.symm.trans entry'),Option.some.inj (live.symm.trans live')⟩

namespace Scalar

theorem malformed (bad : V31.decodeModule bytes = none) (c : Contract) (b : Bounded) :
    c.validate bytes fuel m = false ∧ b.validate bytes fuel m = false := by
  simp [Contract.validate,Bounded.validate,recover,bad]

theorem different_roots {a b : Roots} (other : b.matches m = true)
    (diff : a.entry ≠ b.entry ∨ a.live ≠ b.live) : a.matches m = false := by
  cases ok : a.matches m with
  | false => rfl
  | true =>
    obtain ⟨one,two⟩ := Roots.unique ok other
    exact False.elim (diff.elim (fun h => h one) (fun h => h two))

def WrongRoot (m : Module) (r : Roots) :=
  rootAt m (m.length-2) ≠ some r.entry ∨ rootAt m (m.length-1) ≠ some r.live

theorem reject_root {r : Roots} (bad : WrongRoot m r) : r.matches m = false := by
  cases ok : r.matches m with
  | false => rfl
  | true =>
    obtain ⟨entry,live⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    exact False.elim (bad.elim (fun h => h entry) (fun h => h live))

namespace Contract
variable {c : Contract} {p : V31.Module} {l : Layout}

theorem refuse_root (link : recover bytes c.name fuel = some a)
    (bad : WrongRoot m (c.roots (c.path a))) : c.validate bytes fuel m = false := by
  rw [validate,link,Option.any_some,accepts,reject_root bad,Bool.and_false]

theorem at_link (h : Checked m D) (dec : V31.decodeModule bytes = some p)
    (sig : layout p c.name = some l) (ok : c.validate bytes fuel m = true) :
    c.Adequate p l := by
  obtain ⟨_,_,a,b,good⟩ := c.adequate h ok
  rw [dec] at a
  cases a
  rw [sig] at b
  cases b
  exact good

theorem refuse_denied (h : Checked m D) (dec : V31.decodeModule bytes = some p)
    (sig : layout p c.name = some l)
    (stop : Reachable p.image.code (start l (values c.witness) .contract) (.stop s .denied,w)) :
    c.validate bytes fuel m = false := by
  cases ok : c.validate bytes fuel m with
  | false => rfl
  | true =>
    obtain ⟨_,fin,_⟩ := (at_link h dec sig ok).admitted.2.2
    have wrong := fin.unique stop
    contradiction

theorem refuse_undefined (h : Checked m D) (x : Inputs) (valid : Represents c.params x)
    (bad : c.pre.eval x = none) : c.validate bytes fuel m = false := by
  cases ok : c.validate bytes fuel m with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,good⟩ := c.adequate h ok
    rw [Clause.eval,ite_eq_left (good.point x valid).defined] at bad
    contradiction

theorem refuse_promise (h : Checked m D) (bad : ∀ n, ¬ c.post.holds (values c.witness) n) :
    c.validate bytes fuel m = false := by
  cases ok : c.validate bytes fuel m with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,good⟩ := c.adequate h ok
    obtain ⟨n,_,post⟩ := good.admitted.2.2
    exact False.elim (bad n post)

theorem refuse_fault (h : Checked m D) (dec : V31.decodeModule bytes = some p)
    (sig : layout p c.name = some l) (valid : Represents c.params x)
    (stop : Reachable p.image.code (start l x .contract) (.stop s e,w))
    (bad : ¬ NormalOrDenied e) : c.validate bytes fuel m = false := by
  cases ok : c.validate bytes fuel m with
  | false => rfl
  | true => exact False.elim (((at_link h dec sig ok).point x valid).total.refuse bad stop)

theorem refuse_request (h : Checked m D) (dec : V31.decodeModule bytes = some p)
    (sig : layout p c.name = some l) (valid : Represents c.params x)
    (visit : Reachable p.image.code (start l x .contract) (.run s,w))
    (openRequest : dispatch p.image.code (.run s,w) = Packets.Op.request payload) :
    c.validate bytes fuel m = false := by
  cases ok : c.validate bytes fuel m with
  | false => rfl
  | true =>
    obtain ⟨_,fin,_⟩ := ((at_link h dec sig ok).point x valid).total
    exact False.elim (fin.no_request visit openRequest)

end Contract

theorem Bounded.refuse_root {c : Bounded} (link : recover bytes c.name fuel = some a)
    (bad : WrongRoot m (c.roots (Bounded.path a))) : c.validate bytes fuel m = false := by
  rw [Bounded.validate,link,Option.any_some,Bounded.accepts,reject_root bad,Bool.and_false]

theorem Bounded.refuse {c : Bounded} (h : Checked m D) (spec : c.Interprets dom value)
    (dec : V31.decodeModule bytes = some p) (sig : layout p c.name = some l)
    (yes : dom n = true)
    (stop : Reachable p.image.code (start l (Bounded.inputs n) .frozen) (.stop s e,w))
    (bad : e ≠ .returned (.word (value n))) : c.validate bytes fuel m = false := by
  cases ok : c.validate bytes fuel m with
  | false => rfl
  | true =>
    obtain ⟨_,_,a,b,good⟩ := c.adequate h spec ok
    rw [dec] at a
    cases a
    rw [sig] at b
    cases b
    exact False.elim (bad ((good.point n yes).2.unique stop))

end Scalar
end Oath.BIR.Generic
