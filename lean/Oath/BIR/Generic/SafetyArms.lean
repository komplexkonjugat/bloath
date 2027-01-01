import Oath.BIR.Generic.SafetyEffects

/- A switch can establish the active arm of exactly the value whose
   tag it examined. All predecessors must supply the required facts
   before a block can read its payload, including ordinary jump edges. -/
namespace Oath.BIR.Generic.Safety
set_option backward.match.sparseCases false

abbrev Details := List (Loc × Info)

def Matches (s : State) (data : Loc → Option Info) :=
  ∀ x i, data x = some i → ∃ v, s.frame.get x = some v ∧ i.Holds v

def coversData (data : Loc → Option Info) (ds : Details) :=
  ds.all fun (x,i) => decide (data x = some i)

theorem coversData_sound (live : Matches s data) (ok : coversData data ds) :
    Matches s (fun x => ds.lookup x) := by
  intro x i hit
  obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (x,i) ∈ ds := by rw [eq]; exact List.mem_append_right l (.head _)
  exact live _ _ (of_decide_eq_true (List.all_eq_true.mp ok _ mem))

def Facts.active (a : Facts) (r k : Nat) : Loc → Option Info :=
  match a.last with
  | some (.tag d x decl value) =>
    match a.data x with
    | some (.sum id arms) =>
      if r = d ∧ decl = id then
        fun y => if y = x ∨ y = .reg value then
          (Wire.itemAt arms k).map (.fields (.variant id k) ·) else a.data y
      else a.data
    | _ => a.data
  | _ => a.data

theorem Holds.active {a : Facts} (h : Holds a s m) (read : word s r = some k) :
    Matches s (a.active r k) := by
  unfold Facts.active
  split
  · next d x decl value last =>
    split
    · next id arms found =>
      split
      · next eq =>
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨j,vs,tag,src,reg⟩ := h.witness _ last
        cases Option.some.inj (read.symm.trans tag)
        obtain ⟨_,get,l,is,xs,arm,rfl,pairs⟩ := h.values _ _ found
        cases Option.some.inj (get.symm.trans src)
        intro y i hit
        dsimp only at hit
        split at hit
        · next same =>
          rw [arm,Option.map_some] at hit
          cases hit
          have eq : s.frame.get y = s.frame.get x := by
            rcases same with rfl | rfl
            · rfl
            · exact reg
          exact ⟨_,eq.trans get,xs,rfl,pairs⟩
        · exact h.values _ _ hit
      · exact h.values
    · exact h.values
  · exact h.values

end Oath.BIR.Generic.Safety
