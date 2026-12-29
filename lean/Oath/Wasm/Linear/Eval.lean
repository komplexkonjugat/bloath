import Oath.Wasm.Linear.Live

/- The same scalar lowering and value judgement work in a frame with
   non-word data. Only a successful asWord can justify a scalar read. -/
namespace Oath.Wasm.Structural.Linear
open Oath.BIR (Loc)
open Oath.BIR.Generic (Values Datum)
set_option backward.match.sparseCases false

def expression (index : Loc → Nat) : Expr → Types → Seq
  | .lit n,ts => [(i64 n,ts)]
  | .read x,ts => [(.localGet (index x),ts)]
  | .bin k x y,ts =>
    expression index x ts ++ expression index y (.i64::ts) ++
      [(.numeric k,.i64::.i64::ts)] ++ (if k ≤ 0x5a then [(.numeric 0xad,.i32::ts)] else [])
  | .choose d x y,ts =>
    expression index x ts ++ expression index y (.i64::ts) ++ expression index d (.i64::.i64::ts) ++
      [(.numeric 0xa7,.i64::.i64::.i64::ts),(.select none,.i32::.i64::.i64::ts)]

def Reads (idx : Loc → Nat) (v : Values) (c : Site) (ls : Locals) :=
  ∀ x a, v x = some (.word a) → Has c ls (idx x) a

variable {s : Space} {d : Plan} {l : Layout} {c : Site} {ls : Locals} {r : Ram}
  {v : Values} {xs : Stack} {k a b n : Nat} {index : Loc → Nat}

theorem Live.reads (h : Live s d l c r ls v) : Reads (d.addr l) v c ls :=
  fun _ _ hit => (h.word hit).2

theorem Live.read {st : BIR.Generic.State} (h : Live s d l c r ls st.frame.get)
    (hit : BIR.Generic.word st k = some a) : Eval st.frame.get (reg k) a := by
  obtain ⟨datum,get,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases datum <;> cases eq
  exact ⟨hit,(h.word get).1⟩

theorem Flow.computed (ok : compute k a b = some n) :
    Flow c r ls (raw b::raw a::xs)
      ([(.numeric k,.i64::.i64::types xs)] ++
        if k ≤ 0x5a then [(.numeric 0xad,.i32::types xs)] else []) r ls (raw n::xs) := by
  have observe : (do
      let t := if k ≤ 0x5a then Val.i32 else Val.i64
      let some ⟨[.i64,.i64],[u]⟩ := Numeric.effect k | none
      guard (u = t)
      let .exact z := Numeric.two k (raw a).bits (raw b).bits | none
      return (word t z).bits) = some n := ok
  dsimp only at observe
  split at observe
  · next u eff =>
    obtain ⟨eq,done⟩ := guarded observe
    subst u
    split at done
    · next z eval =>
      cases done
      have step := two (r := r) (c := c) (ls := ls) (xs := xs) eff eval
      split
      · next h =>
        rw [ite_eq_left h] at step
        exact step.seq (pure (fun _ => rfl))
      · next h =>
        rw [ite_eq_right h] at step
        have same : raw (word .i64 z).bits = word .i64 z := by simp only [raw,word,Nat.mod_mod]
        rw [same]; exact step
    · contradiction
  · contradiction

theorem Flow.expr (live : Reads index v c ls) (e : Expr) (val : e.eval v = some n) :
    Flow c r ls xs (expression index e (types xs)) r ls (raw n::xs) := by
  induction e generalizing n xs with
  | read x =>
    obtain ⟨datum,h,eq⟩ := Option.bind_eq_some_iff.mp val
    cases datum <;> cases eq
    exact get (live _ _ h).1 (live _ _ h).2
  | lit a =>
    rw [Expr.eval] at val
    split at val
    · cases val; exact lit (by assumption)
    · contradiction
  | bin k x y ix iy =>
    obtain ⟨a,hx,rest⟩ := Option.bind_eq_some_iff.mp val
    obtain ⟨b,hy,ok⟩ := Option.bind_eq_some_iff.mp rest
    rw [expression,List.append_assoc _ [_]]
    exact ((ix hx).seq (iy hy)).seq (computed ok)
  | choose cond x y ic ix iy =>
    obtain ⟨a,hx,rest⟩ := Option.bind_eq_some_iff.mp val
    obtain ⟨b,hy,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨z,hz,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have wrap : Flow c r ls (raw z::raw b::raw a::xs)
        [(.numeric 0xa7,.i64::.i64::.i64::types xs)] r ls (flag (raw z).bits::raw b::raw a::xs) :=
      pure (fun _ => rfl)
    rw [expression]
    refine (((ix hx).seq (iy hy)).seq (ic hz)).seq (wrap.seq ?_)
    apply pure
    intro fs rest _
    change some (Wasm.Plan.tick (r.run c ls fs rest
      ((if (flag (raw z).bits).bits = 0 then raw b else raw a)::xs))) = _
    split <;> rfl

theorem Flow.test (live : Reads index v c ls) (e : Expr) (val : e.eval v = some n) :
    Flow c r ls [] (expression index e [] ++ [(.numeric 0xa7,[.i64])]) r ls [flag (raw n).bits] :=
  (expr live e val).seq (pure (fun _ => rfl))

def values (indexes : List Nat) (ts : Types := []) : Seq :=
  match indexes with
  | [] => []
  | x::xs => (.localGet x,ts)::values xs (.i64::ts)

theorem Flow.args {src : List Loc} {ns : List Nat} (live : Live s d l c r ls v)
    (h : readArgs v src = some ns) :
    Flow c r ls xs (values (src.map (d.addr l)) (types xs)) r ls ((ns.map raw).reverse ++ xs) ∧
      ns.length = src.length ∧ ∀ n ∈ ns, n < 2^64 := by
  induction src generalizing ns xs with
  | nil => cases h; exact ⟨nil,rfl,fun _ e => nomatch e⟩
  | cons x src ih =>
    rw [readArgs,List.mapM_cons] at h
    obtain ⟨a,first,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest,read,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨datum,hit,val⟩ := Option.bind_eq_some_iff.mp first
    cases datum <;> cases val
    obtain ⟨lt,ty,word⟩ := live.word hit
    obtain ⟨go,len,small⟩ := ih (xs := raw a::xs) read
    rw [List.map_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨(get ty word).seq go,congrArg Nat.succ len,?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl|e
    · exact lt
    · exact small _ e

end Oath.Wasm.Structural.Linear
