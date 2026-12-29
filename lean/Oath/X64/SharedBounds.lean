import Oath.X64.SharedLink

/- Layout requirements are computed on the symbolic rows: distinct
   labels, representable fields and displacements, closure of every
   transfer, and capacities. No stream or ELF reader is run here. -/
namespace Oath.X64.Structural.DSO
open Numeric (Piece)
set_option backward.match.sparseCases false
variable {table : Labels}

def starts (pc : Nat) : Asm → List Nat
  | [] => []
  | .mark _::xs => starts pc xs
  | x::xs => pc :: starts (pc+x.size) xs

def validTarget (pcs : List Nat) : Edge → Bool
  | .branch dest => pcs.any (· == dest)
  | .call dest => pcs.any (· == dest) || (imports.service dest).isSome
  | .other => true
  | _ => false

def limits (table : Labels) (pcs : List Nat) (pc : Nat) : Asm → Bool
  | [] => decide (pc ≤ bodyPC+bodySize)
  | .mark k::xs => decide (address table k = some pc) && limits table pcs pc xs
  | x::xs =>
    (form table pc x).any (fun l => validTarget pcs l.boundary.edge) &&
      limits table pcs (pc+x.size) xs

theorem limits_sound (ok : limits table pcs pc xs = true) :
    ∃ ls, place table pc xs = some ls ∧
      ls.map (fun l => l.boundary.addr) = starts pc xs ∧
      pc + (ls.flatMap Piece.bytes).length ≤ bodyPC+bodySize ∧
      ∀ l ∈ ls, validTarget pcs l.boundary.edge = true := by
  induction xs generalizing pc with
  | nil => exact ⟨[],rfl,rfl,of_decide_eq_true ok,fun _ h => by contradiction⟩
  | cons x xs ih =>
    cases x with
    | mark k =>
      rw [limits] at ok
      obtain ⟨mark,ok⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨ls,tail,rest⟩ := ih ok
      exact ⟨ls,by rw [place,guard,ite_eq_left (of_decide_eq_true mark)]; exact tail,rest⟩
    | fixed | rel =>
      all_goals
        simp only [limits] at ok
        obtain ⟨op,ok⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨l,hit,edge⟩ := (Option.any_eq_true ..).mp op
        obtain ⟨ls,tail,addrs,room,rest⟩ := ih ok
        obtain ⟨⟨_,_⟩,_,eq⟩ := (Option.any_eq_true ..).mp (formed hit).1
        have b := (of_decide_eq_true eq).1
        have size : l.bytes.length = l.boundary.length := by cases l <;> rfl
        refine ⟨l::ls,by simp only [place,hit,bind,Option.bind,tail]; rfl,?_,?_,?_⟩
        · simp only [List.map_cons,b,addrs,starts]
        · rw [List.flatMap_cons,List.length_append,size,b,← Nat.add_assoc]
          exact room
        · intro y mem
          rcases List.mem_cons.mp mem with rfl|later
          · exact edge
          · exact rest y later

theorem close_edges (ok : limits table (starts bodyPC xs) bodyPC xs = true) :
    ∃ ls, place table bodyPC xs = some ls ∧
      (ls.flatMap Piece.bytes).length ≤ bodySize ∧ ls.all (target ls) = true := by
  obtain ⟨ls,link,eq,cap,all⟩ := limits_sound ok
  refine ⟨ls,link,Nat.le_of_add_le_add_left cap,List.all_eq_true.mpr ?_⟩
  intro l mem
  have hit := all l mem
  rw [← eq] at hit
  unfold target Numeric.localEdge
  cases h : l.boundary.edge <;> simp only [validTarget,h,List.any_map,Function.comp_def] at hit
  all_goals first | exact hit | exact Bool.or_eq_true_iff.mpr (.inl hit) | exact rfl | contradiction

end Oath.X64.Structural.DSO
