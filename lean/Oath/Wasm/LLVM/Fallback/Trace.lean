import Oath.Wasm.LLVM.Fallback.Region

/- Trace the acyclic parts of a slice fold between control or memory
   operations. A back edge is compiled once. Keep the low numbered
   source slots and target locals that are live across a trace. -/
namespace Oath.Wasm.Structural.Complete.Fold
open Ground (Eventually must Path)
open BIR (Loc)
open BIR.Generic (Action Code Instruction Datum Wide World point fetch)
open Linear (Ram Context Seq)
open Oath.Wasm.Structural.Float (Map Live Line Represents Kept)
set_option backward.match.sparseCases false
set_option backward.do.legacy true

abbrev Src := BIR.Generic.State
abbrev At := BIR.Generic.Site

def writable (n : Nat) : Loc → Bool
  | .reg _ => true
  | .slot i => n ≤ i

def allowed (n : Nat) : Action → Bool
  | .literal .. | .array .. | .jump .. => true
  | .copy i j take => writable n i && (!take || writable n j)
  | .fp i op => writable n i && op.kill.all (writable n)
  | .simd i _ op _ => writable n i && op.kill.all (writable n)
  | _ => false

def Stable (n : Nat) (s u : Src) :=
  ∀ j, j < n → u.frame.get (.slot j) = s.frame.get (.slot j)

def Visits (p : Code) (w : World) (s u : Src) :=
  ∃ k, Path (Wide p) (.run s,w) k (.run u,w)

structure Part where
  pos : At
  map : Map
  lines : List Line

def Part.code (b : Part) := b.lines.flatMap Float.Line.code

def trace (p : Code) (protect : Nat) : Nat → At → Map → Option Part
  | 0,_,_ => none
  | fuel+1,k,d => do
    let row ← fetch p k
    if !allowed protect row.action then return ⟨k,d,[]⟩
    let l ← Float.lower d row.action
    let b ← trace p protect fuel (Heap.successor k l.next.jump) l.next.map
    return ⟨b.pos,b.map,l::b.lines⟩

def checks (c : Site) (rest : List Instr) : List Line → Bool
  | [] => c.ready rest []
  | l::ls =>
    let tail := Linear.ops (ls.flatMap Line.code) ++ rest
    Region.clean c l.code && c.ready tail [] && checks c rest ls

def Part.ready (b : Part) (c : Site) (rest : List Instr) :=
  (store (Region.isolated c).m).typesOK &&
  ((Region.isolated c).m.definition c.fn.index == some c.fn) &&
  c.ready (Linear.ops b.code ++ rest) [] && checks c rest b.lines

variable {p : Code} {s u : Src} {w : World} {row : Instruction} {n fuel : Nat}
  {i : Loc} {kill : Option Loc} {v : Datum} {d : Map} {l : Line} {b : Part}
  {c : Site} {ls : Locals} {r : Ram} {rest : List Instr} {goal : State → Prop}

theorem unchanged (dst : writable n i) (src : kill.all (writable n)) :
    Stable n s (s.write i v kill) := by
  intro j lt
  have a : Loc.slot j ≠ i := by rintro rfl; exact Nat.not_le_of_lt lt (of_decide_eq_true dst)
  have b : some (Loc.slot j) ≠ kill := by
    rintro rfl; exact Nat.not_le_of_lt lt (of_decide_eq_true src)
  simp [BIR.Stack.write,BIR.Frame.write,a,b]

def One (p : Code) (n : Nat) (s : Src) (w : World) (c : Site) (ls : Locals) (d : Map) (l : Line) :=
  l.next.map.top = d.top+l.count ∧
  ∃ (α : Type) (pred : α → Prop) (dst : α → Locals) (out : α → Src),
    Float.Runs c ls [] l.code pred dst (fun _ => []) ∧
    ∀ a, pred a → Wide p (.run s,w) (.run (out a),w) ∧ Stable n s (out a) ∧
      Kept c ls d.top (dst a) l.next.map.top ∧ Float.Continues c (dst a) s l.next (out a)

theorem compute {q : Float.Chunk} {pred : Datum → Prop}
    (h : Live d c ls s.frame.get) (go : Float.Computes c ls d.top q pred)
    (yes : writable n i && kill.all (writable n))
    (step : ∀ v, pred v → Wide p (.run s,w) (.run (s.write i v kill),w)) :
    One p n s w c ls d (Float.storeAt d i kill q) := by
  obtain ⟨_,_,_,out,run,reps,same⟩ := go
  obtain ⟨dst,src⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨rfl,_,_,_,fun a => s.write i (out a) kill,run,?_⟩
  intro a ok
  obtain ⟨kept,rep⟩ := reps _ ok
  exact ⟨step _ ((same _).mpr ⟨_,ok,rfl⟩),unchanged dst src,kept,rfl,rfl,h.assign _ _ kept rep⟩

theorem plain (hit : fetch p (point s) = some row) (h : Live d c ls s.frame.get)
    (yes : allowed n row.action) (other : row.action.floating = false)
    (low : (do return Float.Line.mk (← Float.pass d row.action) 0 [] : Option Line) = some l)
    (w : World) : One p n s w c ls d l := by
  ·
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨top,u,step,live⟩ := Float.pass_ok hit h get w
    refine ⟨top,Unit,fun _ => True,fun _ => ls,fun _ => u,Float.Exact.nil,fun _ _ =>
      ⟨(step _).mpr rfl,?_,by dsimp only; rw [top]; exact fun a => a,live⟩⟩
    have same {z : Src} (ok : BIR.Generic.execute p w.mode s w.memory row =
        .tick (.run z) w.memory) : u = z := by
      have eq := (step _).mp (.canonical ((BIR.Generic.tick_iff hit w ok).mpr rfl))
      cases eq; rfl
    cases act : row.action <;> rw [act] at yes <;> try contradiction
    case fp | simd => rw [act] at other; contradiction
    case literal r x =>
      rw [same (z := BIR.Generic.write s r x) (by simp only [BIR.Generic.execute,act])]
      exact unchanged rfl rfl
    case jump j =>
      rw [same (z := s.goto j) (by simp only [BIR.Generic.execute,act])]
      exact fun _ _ => rfl
    case copy a x take =>
      rw [act] at get
      obtain ⟨_,q,_⟩ := Option.bind_eq_some_iff.mp get
      obtain ⟨v,read,_⟩ := h _ _ q
      rw [same (z := s.write a v (if take then some x else none)) (by simp [BIR.Generic.execute,act,read])]
      exact unchanged (Bool.and_eq_true_iff.mp yes).1 (by cases take <;> exact (Bool.and_eq_true_iff.mp yes).2)
    case array j size xs =>
      rw [act] at get
      cases size <;> try contradiction
      obtain ⟨_,q,_⟩ := Option.bind_eq_some_iff.mp get
      obtain ⟨as,read,rep⟩ := h.gather q
      have fit := List.all_eq_true.mpr (fun z hz => decide_eq_true (Float.data_small rep z hz))
      have run := (BIR.Generic.array_words read fit j p w.mode w.memory).1
      rw [same (z := s.write (.reg j) (Float.array _ as)) (by
        simp only [BIR.Generic.execute,act] at run ⊢; exact run)]
      exact unchanged rfl rfl

theorem single (hit : fetch p (point s) = some row) (h : Live d c ls s.frame.get)
    (yes : allowed n row.action) (low : Float.lower d row.action = some l)
    (ty : Float.slots c d.top l.count) (w : World) : One p n s w c ls d l := by
  cases act : row.action <;> rw [act] at low
  case fp i op =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨_,ok,go⟩ := Float.fp_ok h get ty
    rw [act] at yes
    apply compute h go yes
    rintro _ ⟨_,choice,rfl⟩
    exact .scalar hit act ok choice
  case simd i t op bytes =>
    obtain ⟨_,get,eq⟩ := Option.bind_eq_some_iff.mp low
    cases eq
    obtain ⟨_,ok,go⟩ := Float.simd_ok h get ty
    rw [act] at yes
    exact compute h go yes (fun _ choice => .lanes hit act ok choice)
  all_goals exact plain hit h yes (by rw [act]; rfl) (by rw [act]; exact low) w

theorem simulate (tr : trace p n fuel (point s) d = some b)
    (layout : b.ready c rest) (slots : Float.slots (Region.isolated c) d.top (b.lines.map Line.count).sum)
    (env : Context c r ls []) (live : Live d (Region.isolated c) ls s.frame.get)
    (w : World)
    (cont : ∀ u ls', Visits p w s u → Stable n s u → u.saved = s.saved →
      point u = b.pos → Context c r ls' [] → Kept (Region.isolated c) ls d.top ls' b.map.top →
      Live b.map (Region.isolated c) ls' u.frame.get →
      Eventually (must Step) goal (r.run c ls' [] rest [])) :
    Eventually (must Step) goal (r.run c ls [] (Linear.ops b.code ++ rest) []) := by
  induction fuel generalizing s ls b d with
  | zero => contradiction
  | succ fuel ih =>
    rw [trace] at tr
    obtain ⟨row,hit,tail⟩ := Option.bind_eq_some_iff.mp tr
    split at tail
    · cases tail
      exact cont s ls ⟨0,.nil⟩ (fun _ _ => rfl) rfl rfl env (fun a => a) live
    · next yes =>
      have ok : allowed n row.action := by simpa using yes
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨l,low,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨z,next,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      simp only [Part.ready,checks,Bool.and_eq_true_iff] at layout
      obtain ⟨⟨⟨types,defn⟩,_⟩,⟨check,endOK⟩,more⟩ := layout
      rw [List.map_cons,List.sum_cons] at slots
      obtain ⟨ty,after⟩ := Float.slots_split slots
      obtain ⟨top,_,_,dst,out,run,go⟩ := single hit live ok low ty w
      rw [← top] at after
      simp only [Part.code,List.flatMap_cons,Linear.ops,List.map_append,List.append_assoc]
      apply Region.run env types defn check endOK run
      intro a ha e
      obtain ⟨step,kept,old,pc,stack,values⟩ := go a ha
      rw [← pc] at next
      refine ih next (by simp only [Part.ready,Bool.and_eq_true_iff]; exact
        ⟨⟨⟨types,defn⟩,endOK⟩,more⟩) after e values ?_
      rintro u l ⟨_,path⟩ fixed saved pos ctx keep result
      exact cont u l ⟨_,Ground.join (.more .nil step) path⟩ (fun j lt => (fixed j lt).trans
        (kept j lt)) (saved.trans stack) pos ctx (fun h => keep (old h)) result

end Oath.Wasm.Structural.Complete.Fold
