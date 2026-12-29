import Oath.X64.Step

namespace Oath.X64
set_option backward.match.sparseCases false

namespace Plan

def Next : Plan → Machine → Prop
  | .exact out,t => t = out
  | .produce p,t => ∃ bits, p.Allowed bits ∧ t = p.commit bits

def usual : Plan → Machine
  | .exact out => out
  | .produce p => p.commit p.usual

theorem usual_next (p : Plan) : p.Next p.usual := by
  cases p with
  | exact => rfl
  | produce q => exact ⟨_,q.usual_allowed,rfl⟩

-- A payload specifies only the active result bits. The instruction
-- determines the destination, merge source, upper bits and MXCSR.
def answer : Plan → Option Nat → Option Machine
  | p,none => some p.usual
  | .exact _,some _ => none
  | .produce p,some y => if p.permits y then some (p.commit y) else none

theorem answer_iff {p : Plan} : p.Next t ↔ ∃ r, p.answer r = some t := by
  constructor
  · cases p with
    | exact out =>
      intro h
      exact ⟨none,congrArg some (Eq.symm h)⟩
    | produce q =>
      rintro ⟨y,h,rfl⟩
      exact ⟨some y,ite_eq_left (Production.permits_iff.mpr h)⟩
  · rintro ⟨_|y,h⟩
    · cases h; exact usual_next _
    · cases p with
      | exact => contradiction
      | produce q =>
        rw [answer] at h
        split at h
        · next ok => exact ⟨_,Production.permits_iff.mp ok,(Option.some.inj h).symm⟩
        · contradiction

end Plan

namespace Machine

def Step (s t : Machine) := ∃ p, s.issue = .ok p ∧ p.Next t

def step (s : Machine) (reply : Option Nat := none) : Option Machine := do
  let .ok p := s.issue | none
  p.answer reply

variable {s t : Machine} {p : Plan}

theorem step_iff : Step s t ↔ ∃ r, s.step r = some t := by
  constructor
  · rintro ⟨q,h,next⟩
    obtain ⟨r,ans⟩ := Plan.answer_iff.mp next
    exact ⟨r,by rw [step,h]; exact ans⟩
  · rintro ⟨r,h⟩
    unfold step at h
    split at h
    · next q ok => exact ⟨q,ok,Plan.answer_iff.mpr ⟨r,h⟩⟩
    · contradiction

/-- Every reply is enabled precisely by the issued plan. A proof about
    the usual reply alone does not establish a universal postcondition. -/
theorem step_sound (ok : s.issue = .ok p) : Ground.must Step s p.Next := by
  refine ⟨⟨_,_,ok,p.usual_next⟩,?_⟩
  rintro u ⟨q,other,h⟩
  cases Except.ok.inj (other.symm.trans ok)
  exact h

theorem must_iff (ok : s.issue = .ok p) (post : Machine → Prop) :
    Ground.must Step s post ↔ ∀ u, p.Next u → post u :=
  ⟨fun h u next => h.2 u ⟨p,ok,next⟩,
   fun all => ⟨(step_sound ok).1,fun u edge => all u ((step_sound ok).2 u edge)⟩⟩

theorem produce_iff {q : Production} (ok : s.issue = .ok (.produce q)) :
    Step s t ↔ ∃ y, q.Allowed y ∧ t = q.commit y :=
  ⟨(step_sound ok).2 t,fun h => ⟨_,ok,h⟩⟩

theorem bad_mxcsr (bad : MXCSR.valid s.mxcsr = false) : ¬ Step s t := by
  rintro ⟨_,ok,_⟩
  rw [issue,bad] at ok
  contradiction

theorem integer {core : State} (valid : MXCSR.valid s.mxcsr = true) (h : s.core.step = .ok core) :
    Ground.must Step s (fun t => t = {s with core}) := by
  obtain ⟨i,code,run⟩ := Oath.X64.step_iff.mp h
  have ok : s.issue = .ok (.exact {s with core}) := by
    rw [issue,ite_eq_left valid,ByteMap.fetch_iff.mpr code]
    change s.exec i = _
    rw [exec,run]
  exact step_sound ok

theorem sd_code {m : ByteMap} (ok : readSD (m.window pc 15) = some f) :
    m.Executable pc (Fields.codec.write f) := by
  obtain ⟨⟨a,rest⟩,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ByteMap.window_exec (Fields.codec.exactBytes read).2

theorem fetched (ok : s.issue = .ok p) :
    MXCSR.valid s.mxcsr = true ∧
      ((∃ i, s.core.mem.Executable s.core.pc (encode i) ∧ s.exec i = .ok p) ∨
       (∃ f, s.core.mem.Executable s.core.pc (Fields.codec.write f) ∧
         readSD (s.core.mem.window s.core.pc 15) = some f ∧ s.execSD f = .ok p)) := by
  unfold issue at ok
  split at ok
  · next valid =>
    refine ⟨valid,?_⟩
    split at ok
    · next i read => exact .inl ⟨i,ByteMap.fetch_exec read,ok⟩
    · split at ok
      · next f read => exact .inr ⟨f,sd_code read,read,ok⟩
      · contradiction
  · contradiction

def drive (s : Machine) : List (Option Nat) → Option Machine
  | [] => some s
  | r::rs => do (← s.step r).drive rs

theorem drive_path (h : s.drive rs = some t) : Ground.Path Step s rs.length t := by
  induction rs generalizing s with
  | nil => cases h; exact .nil
  | cons r rs ih =>
    obtain ⟨u,move,tail⟩ := Option.bind_eq_some_iff.mp h
    have edge : Ground.Path Step s 1 u := .more .nil (step_iff.mpr ⟨r,move⟩)
    rw [List.length_cons,Nat.add_comm]
    exact Ground.join edge (ih tail)

end Machine
end Oath.X64
