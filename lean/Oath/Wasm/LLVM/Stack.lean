import Oath.Wasm.LLVM.Path

/- A symbolic stack cell has a fixed machine type. Typing the residual
   code, suspended contexts and local declarations is independent of the
   valuation. Labels with saved operands are outside this fragment. -/
namespace Oath.Wasm.LLVM
set_option backward.match.sparseCases false

structure V where
  ty : Val
  e : E

def V.eval (ρ : Env) (v : V) := word v.ty (v.e.eval ρ)
def V.const (v : Value) : V := ⟨v.ty,.num v.bits⟩

theorem V.literal (ρ : Env) (v : Value) : (V.const v).eval ρ = v := by
  cases v with
  | mk _ _ h => simp [const,eval,E.eval,word,Nat.mod_eq_of_lt h]

theorem V.bits (ρ : Env) {v : V} (lt : v.e.hi < 2^v.ty.width) :
    (v.eval ρ).bits = v.e.eval ρ := Nat.mod_eq_of_lt (E.small ρ lt)

structure F where
  fn : Definition
  code : List Instr
  locals : List (Nat × V)
  stack : List V := []
  labels : List Label := []

def F.eval (ρ : Env) (f : F) : Frame :=
  ⟨f.fn,f.code,f.locals.map (Prod.map id (V.eval ρ)),f.stack.map (V.eval ρ),f.labels⟩

structure W where
  store : Instance
  out : Types
  frame : F
  callers : List F := []

def W.cursor (s : W) (ρ : Env) : Cursor :=
  ⟨s.store,s.out,s.frame.eval ρ,s.callers.map (F.eval ρ)⟩

def W.eval (s : W) (ρ : Env) := (s.cursor ρ).state
def W.stack (s : W) (xs : List V) := {s with frame := {s.frame with stack := xs}}
def W.push (s : W) (v : V) := s.stack (v :: s.frame.stack)
def W.code (s : W) (ops : List Instr) := {s with frame := {s.frame with code := ops}}

def blank : Env := ⟨fun _ => 0,fun _ => 0⟩

theorem mapped (ρ : Env) (xs : List V) : types (xs.map (V.eval ρ)) = xs.map V.ty := by
  rw [types,List.map_map]; rfl

theorem lookup (ρ : Env) (xs : List (Nat × V)) (i : Nat) :
    (xs.map (Prod.map id (V.eval ρ))).lookup i = (xs.lookup i).map (V.eval ρ) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j,v⟩ := p
    simp only [List.map_cons,Prod.map_apply,id_eq,List.lookup_cons]
    cases i == j <;> first | exact ih | rfl

-- Reduce only the selected continuation. Generating splitters for all
-- the imported fall-through patterns would introduce classical choice.
theorem bind_at {α β : Type} {x : Option α} {y : α} (e : x = some y) (f : α → Option β) :
    (x >>= f) = f y := by rw [e]; rfl

theorem F.uniform (f : F) (ρ σ : Env) (m : Module) (ts : Types) :
    (f.eval ρ).typed m ts = (f.eval σ).typed m ts := by
  have get (i : Nat) : ((f.eval ρ).get i).isSome = ((f.eval σ).get i).isSome := by
    have atLoc (r : Env) : (f.eval r).locals.lookup i = (f.locals.lookup i).map (V.eval r) :=
      lookup r _ _
    have ty (r : Env) : localType (f.eval r).fn.sig (f.eval r).fn.body i =
        localType f.fn.sig f.fn.body i := rfl
    delta Frame.get
    rw [atLoc ρ,atLoc σ,ty ρ,ty σ]
    cases localType f.fn.sig f.fn.body i with
    | none => rfl
    | some t =>
      cases f.locals.lookup i with
      | none => rfl
      | some v =>
        change (guard (v.ty == t) >>= fun _ => some (v.eval ρ)).isSome =
          (guard (v.ty == t) >>= fun _ => some (v.eval σ)).isSome
        cases v.ty == t <;> rfl
  unfold Frame.typed
  rw [funext get]
  simp only [eval,List.all_map,mapped]
  rfl

theorem callers_uniform (fs : List F) (ρ σ : Env) (m : Module) (out ts : Types) :
    Frame.callers m out ts (fs.map (F.eval ρ)) = Frame.callers m out ts (fs.map (F.eval σ)) := by
  induction fs generalizing ts with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,List.map_cons,Frame.callers,Frame.callers,F.uniform _ ρ σ,ih]
    rfl

theorem W.uniform (s : W) (ρ σ : Env) : (s.eval ρ).typed = (s.eval σ).typed := by
  change (s.store.typesOK && (!s.store.poisoned &&
    Frame.callers _ _ _ ((s.frame::s.callers).map (F.eval ρ)))) = _
  rw [callers_uniform _ ρ σ]; rfl

def F.fresh (i : Nat) (f : F) :=
  f.locals.all (fun v => v.2.e.fresh i) && f.stack.all (fun v => v.e.fresh i)

def W.fresh (i : Nat) (s : W) := (s.frame::s.callers).all (F.fresh i)

theorem F.stable (ρ : Env) (i a : Nat) {f : F} (h : f.fresh i) :
    f.eval (E.extend ρ i a) = f.eval ρ := by
  obtain ⟨ls,xs⟩ := Bool.and_eq_true_iff.mp h
  unfold eval
  congr 1
  · apply List.map_congr_left
    intro p hp
    change (p.1,p.2.eval _) = (p.1,p.2.eval _)
    rw [V.eval,V.eval,E.stable ρ i a (List.all_eq_true.mp ls p hp)]
  · apply List.map_congr_left
    intro v hv
    simp only [V.eval,E.stable ρ i a (List.all_eq_true.mp xs v hv)]

theorem W.stable (ρ : Env) (i a : Nat) {s : W} (h : s.fresh i) :
    s.cursor (E.extend ρ i a) = s.cursor ρ := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
  unfold cursor
  rw [F.stable _ _ _ head]
  congr 1
  exact List.map_congr_left fun f hf => F.stable _ _ _ (List.all_eq_true.mp tail f hf)

theorem pop (ρ : Env) (args rest : List V) :
    operands (args.map V.ty) ((args ++ rest).map (V.eval ρ)) =
      some (args.map (V.eval ρ),rest.map (V.eval ρ)) := by
  have len : (args.map (V.eval ρ)).length = (args.map V.ty).length := by simp
  simp only [operands,List.map_append,List.take_left' len,List.drop_left' len,mapped,ite_true]

end Oath.Wasm.LLVM
