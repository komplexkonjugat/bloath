import Oath.Wasm.Heap.Sound

/- A row has to account for every target reply, and every source
   choice must have a witness on the target. Use actual typed Step
   paths, including the path to the continuation of an arithmetic op. -/
namespace Oath.Wasm.Structural.Float
open Oath.Ground (Path Eventually must)
open Linear (Seq ops ready ready_append)
set_option backward.match.sparseCases false

def Reaches (s t : State) := ∃ n, Path Step s n t

structure Covers (s : State) {α : Type} (p : α → Prop) (out : α → State) : Prop where
  all : ∀ goal, (∀ a, p a → Eventually (must Step) goal (out a)) → Eventually (must Step) goal s
  each : ∀ a, p a → Reaches s (out a)

variable {s t u : State} {α β : Type} {p : α → Prop} {q : β → Prop}
  {f : α → State} {g : β → State}

theorem Reaches.join (a : Reaches s t) (b : Reaches t u) : Reaches s u := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  exact ⟨_,Ground.join x y⟩

theorem Covers.bind {r : α → β → Prop} (x : Covers s p f)
    (y : ∀ a, p a → Covers (f a) (r a) g)
    (eq : ∀ b, q b ↔ ∃ a, p a ∧ r a b) : Covers s q g := by
  refine ⟨fun goal h => x.all goal (fun a ha =>
    (y a ha).all goal (fun b hb => h b ((eq b).mpr ⟨a,ha,hb⟩))),?_⟩
  intro b hb
  obtain ⟨a,ha,h⟩ := (eq b).mp hb
  exact (x.each a ha).join ((y a ha).each b h)

theorem Covers.step (live : ∃ t, Step s t)
    (h : ∀ t, Step s t ↔ ∃ a, p a ∧ t = f a) : Covers s p f := by
  refine ⟨?_,fun a ha => ⟨1,.more .nil ((h _).mpr ⟨a,ha,rfl⟩)⟩⟩
  intro goal done
  refine .step _ (Step s) ⟨live,fun _ e => e⟩ ?_
  intro t e
  obtain ⟨a,ha,rfl⟩ := (h t).mp e
  exact done a ha

def Fixed (s t : State) := Covers s (fun _ : Unit => True) (fun _ => t)

theorem Fixed.tick (h : issue s = some (.tick t)) : Fixed s t :=
  Covers.step ⟨_,_,h,.tick⟩ (fun u => (tick_exact h u).trans
    ⟨fun eq => ⟨(),trivial,eq⟩,fun ⟨_,_,eq⟩ => eq⟩)

theorem Fixed.before (x : Fixed s t) (y : Covers t p f) : Covers s p f :=
  ⟨fun goal h => x.all goal (fun _ _ => y.all goal h),
   fun a ha => (x.each () trivial).join (y.each a ha)⟩

theorem Covers.after (x : Covers s p f) {h : α → State}
    (y : ∀ a, p a → Fixed (f a) (h a)) : Covers s p h :=
  ⟨fun goal k => x.all goal (fun a ha => (y a ha).all goal (fun _ _ => k a ha)),
   fun a ha => (x.each a ha).join ((y a ha).each () trivial)⟩

-- Each sequence carries the input stack at each instruction. Erase
-- these annotations for the binary, retaining checks on actual suffixes.
structure Runs (c : Site) (ls : Locals) (xs : Stack) (code : Seq)
    {α : Type} (p : α → Prop) (dst : α → Locals) (out : α → Stack) : Prop where
  env : Env c ls [] → ∀ a, p a → Env c (dst a) []
  run : ∀ {rest}, Env c ls [] → ready c rest code →
    (∀ a, p a → c.ready rest (types (out a))) →
    c.ready (ops code ++ rest) (types xs) ∧
      Covers (c.atOps ls [] (ops code ++ rest) xs) p (fun a => c.atOps (dst a) [] rest (out a))

abbrev Exact (c : Site) (ls : Locals) (xs : Stack) (code : Seq) (ls' : Locals) (ys : Stack) :=
  Runs c ls xs code (fun _ : Unit => True) (fun _ => ls') (fun _ => ys)

variable {c : Site} {ls mid last : Locals} {xs ys zs : Stack} {a b : Seq}
  {dst dst' : α → Locals} {out out' : α → Stack} {d : β → Locals} {o : β → Stack}

theorem Exact.nil : Exact c ls xs [] ls xs := by
  refine ⟨fun e _ _ => e,fun _ _ h => ⟨h () trivial,?_⟩⟩
  exact ⟨fun _ done => done () trivial,fun _ _ => ⟨0,.nil⟩⟩

theorem Exact.one {op : Instr} (update : Env c ls [] → Env c mid [])
    (tick : ∀ rest, dispatch (c.atOps ls [] (op::rest) xs) = some (.tick (c.atOps mid [] rest ys))) :
    Exact c ls xs [(op,types xs)] mid ys := by
  refine ⟨fun e _ _ => update e,?_⟩
  intro rest e ok after
  have hit := (Bool.and_eq_true_iff.mp ok).1
  exact ⟨hit,Fixed.tick (issuing (e.typed hit) ((update e).typed (after () trivial)) rfl (tick rest))⟩

theorem Exact.pure {op : Instr}
    (tick : ∀ rest, dispatch (c.atOps ls [] (op::rest) xs) = some (.tick (c.atOps ls [] rest ys))) :
    Exact c ls xs [(op,types xs)] ls ys := one id tick

theorem Exact.pre (x : Exact c ls xs a mid ys) (y : Runs c mid ys b p dst out) :
    Runs c ls xs (a ++ b) p dst out := by
  refine ⟨fun e => y.env (x.env e () trivial),?_⟩
  intro rest e ok after
  obtain ⟨left,right⟩ := ready_append ok
  obtain ⟨tail,go⟩ := y.run (x.env e () trivial) right after
  obtain ⟨first,start⟩ := x.run e left (fun _ _ => tail)
  simp only [ops,List.map_append,List.append_assoc]
  exact ⟨first,Fixed.before start go⟩

theorem Exact.seq (x : Exact c ls xs a mid ys) (y : Exact c mid ys b last zs) :
    Exact c ls xs (a ++ b) last zs := x.pre y

theorem Exact.only (x : Exact c ls xs a mid ys) {z : α} :
    Runs c ls xs a (Eq z) (fun _ => mid) (fun _ => ys) := by
  refine ⟨fun e _ _ => x.env e () trivial,?_⟩
  intro rest e ok after
  obtain ⟨first,go⟩ := x.run e ok (fun _ _ => after z rfl)
  exact ⟨first,fun goal h => go.all goal (fun _ _ => h z rfl),fun _ _ => go.each () trivial⟩

theorem Runs.post (x : Runs c ls xs a p dst out)
    (y : ∀ j, p j → Exact c (dst j) (out j) b (dst' j) (out' j)) :
    Runs c ls xs (a ++ b) p dst' out' := by
  refine ⟨fun e j h => (y j h).env (x.env e j h) () trivial,?_⟩
  intro rest e ok after
  obtain ⟨left,right⟩ := ready_append ok
  have tail := fun j h => (y j h).run (x.env e j h) right (fun _ _ => after j h)
  obtain ⟨first,start⟩ := x.run e left (fun j h => (tail j h).1)
  simp only [ops,List.map_append,List.append_assoc]
  exact ⟨first,start.after (fun j h => (tail j h).2)⟩

theorem Runs.bind {r : α → β → Prop} (x : Runs c ls xs a p dst out)
    (y : ∀ i, p i → Runs c (dst i) (out i) b (r i) d o)
    (eq : ∀ j, q j ↔ ∃ i, p i ∧ r i j) :
    Runs c ls xs (a ++ b) q d o := by
  constructor
  · intro e j h
    obtain ⟨i,hi,hj⟩ := (eq j).mp h
    exact (y i hi).env (x.env e i hi) j hj
  intro rest e ok after
  obtain ⟨left,right⟩ := ready_append ok
  have tail := fun i h => (y i h).run (x.env e i h) right
    (fun j hj => after j ((eq j).mpr ⟨i,h,hj⟩))
  obtain ⟨first,start⟩ := x.run e left (fun i h => (tail i h).1)
  simp only [ops,List.map_append,List.append_assoc]
  exact ⟨first,start.bind (fun i h => (tail i h).2) eq⟩

theorem Runs.map (x : Runs c ls xs a p dst out)
    (forward : ∀ i, p i → ∃ j, q j ∧ dst i = d j ∧ out i = o j)
    (back : ∀ j, q j → ∃ i, p i ∧ dst i = d j ∧ out i = o j) :
    Runs c ls xs a q d o := by
  constructor
  · intro e j h
    obtain ⟨i,hi,eq,_⟩ := back j h
    rw [← eq]; exact x.env e i hi
  intro rest e ok after
  have tail : ∀ i, p i → c.ready rest (types (out i)) := by
    intro i hi
    obtain ⟨j,hj,_,eq⟩ := forward i hi
    rw [eq]; exact after j hj
  obtain ⟨first,go⟩ := x.run e ok tail
  refine ⟨first,?_,?_⟩
  · intro goal k
    apply go.all
    intro i hi
    obtain ⟨j,hj,eq,val⟩ := forward i hi
    rw [eq,val]; exact k j hj
  · intro j hj
    obtain ⟨i,hi,eq,val⟩ := back j hj
    rw [← eq,← val]; exact go.each i hi

end Oath.Wasm.Structural.Float
