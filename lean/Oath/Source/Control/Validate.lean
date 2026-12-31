import Oath.Source.Control.Bounds

/- Walk only the actual linked instructions. At a loop check one
   arbitrary iteration, including exits to enclosing continuations. At
   a call check the continuation for an arbitrary result of the declared
   type. The entry of every demanded definition is checked separately. -/
namespace Oath.Source.Control
open Scalar (Value TypeOf Store Facts Row)
open BIR.Generic (Code Action Instruction Binding fetch)
set_option backward.match.sparseCases false

abbrev Go := Nat → Heads → Store → Facts → Flow → Bool

inductive Candidate where
  | simple (r : Row)
  | direct (dst width target : Nat) (bs : List Binding) (data : Bytes)

def Candidate.action : Candidate → Action
  | .simple r => r.action
  | .direct d w g bs data => .direct d w g bs data

def propose (t : Flow) : Action → Option Candidate
  | .direct d w g bs data => some (.direct d w g bs data)
  | a =>
    let hint := match t with
      | .perform _ op l r _ => Scalar.Tree.perform op l r fun _ => .outside
      | .test .. | .loop .. | .again .. | .call .. | .ret .. | .fail .. | .outside => .outside
    (Scalar.propose hint a).map .simple

-- Exit trampolines, local initialization and range setup can all
-- precede the next header. Walk these instructions in the current
-- store until a jump reaches the block that starts the loop test.
def setup (p : Code) (id block : Nat) : Bool :=
  let first := p.find? fun (k,i) => k.definition == id && k.block == block &&
    !(i.action matches .copy .. | .literal ..)
  first.any fun (_,i) => i.action matches .jump _

def jump (q : Context) (d : Definition) (go : Go) (forks : Nat) (hs : Heads)
    (s : Store) (facts : Facts) (t : Flow) (j : Nat) : Bool :=
  let skip := fun _ : Unit => go forks hs (s.goto j) facts t
  match t with
  | .loop label ns vs body =>
    if setup q.code d.id j then skip () else
    match suggest q.code d hs s label j ns vs with
    | none => false
    | some ps =>
      let head := Header.mk label j ps (body ())
      aligned s vs ps && go forks (head::hs) (headerStore head) [] head.body
  | .again label vs =>
    match findHead label hs with
    | none => false
    | some (h,_) => if j = h.block then aligned s vs h.pins else skip ()
  | .perform .. | .test .. | .call .. | .ret .. | .fail .. | .outside => skip ()

def accept (q : Context) (d : Definition) (go : Go) (forks : Nat) (hs : Heads)
    (s : Store) (facts : Facts) (t : Flow) (origin : BIR.Origin) : Candidate → Bool
  | .simple (.literal dst n) =>
    match d.info.layout.get (.reg dst) with
    | none => false
    | some ty => if n < 2^ty.width then go forks hs (s.write (.reg dst) (.lit ty n)) facts t else false
  | .simple (.copy dst src take) =>
    match s.get src with
    | none => false
    | some v => if d.info.layout.get dst = some v.ty then
        go forks hs (s.write dst v (if take then some src else none)) facts t
      else false
  | .simple (.jump j) => jump q d go forks hs s facts t j
  | .simple (.calc op dst l r inf) =>
    match t with
    | .perform o k a b next =>
      if op = k ∧ s.get (.reg l) = some a ∧ s.get (.reg r) = some b ∧
          a.ty = k.input ∧ b.ty = k.input ∧ d.info.layout.get (.reg dst) = some k.output ∧
          origin = some o ∧ (inf = false ∨ inferred facts a b k = true) then
        go forks hs (s.write (.reg dst) (.app k a b)) facts (next ())
      else false
    | .test .. | .loop .. | .again .. | .call .. | .ret .. | .fail .. | .outside => false
  | .simple (.branch c y n) =>
    -- Some lowerings materialize the short-circuit result at a join.
    -- Follow only a proven literal without consuming a source test.
    match (s.get (.reg c)).bind Scalar.known with
    | some a => go forks hs (s.goto (if a = 1 then y else n)) facts t
    | none =>
      match t with
      | .test v yes no =>
        if s.get (.reg c) = some v ∧ v.ty = .boolean ∧ forks < 12 then
          go (forks+1) hs (s.goto y) ((v,true)::facts) (yes ()) &&
          go (forks+1) hs (s.goto n) ((v,false)::facts) (no ())
        else false
      | .perform .. | .loop .. | .again .. | .call .. | .ret .. | .fail .. | .outside => false
  | .simple (.ret r) =>
    match t with
    | .ret v => decide (s.get (.reg r) = some v ∧ v.ty = d.f.result)
    | .perform .. | .test .. | .loop .. | .again .. | .call .. | .fail .. | .outside => false
  | .simple (.trap k) =>
    match t with
    | .fail j o => decide (j = k ∧ origin = some o ∧ (k = 4 ∨ k = 5 ∨ k = 8))
    | .perform .. | .test .. | .loop .. | .again .. | .call .. | .ret .. | .outside => false
  | .direct dst width id bs _ =>
    match t with
    | .call o fn args ty next =>
      match q.db.lookup fn, q.layouts.lookup fn with
      | some f,some l =>
        if origin = some o ∧ l.layout.entry = id ∧ ty = f.result ∧ width = ty.width ∧
            d.info.layout.get (.reg dst) = some ty ∧ agrees s 0 f.params args bs = true then
          let cell := resultCell d.f.params.length o
          go forks hs (resume s dst cell ty) (keep cell facts) (next ())
        else false
      | none,_ | some _,none => false
    | .perform .. | .test .. | .loop .. | .again .. | .ret .. | .fail .. | .outside => false

def walk (q : Context) (d : Definition) : Nat → Go
  | 0 => fun _ _ _ _ _ => false
  | k+1 => fun forks hs s facts t =>
    match fetch q.code (d.site s) with
    | none => false
    | some i =>
      match propose t i.action with
      | none => false
      | some a =>
        if i.action = a.action then accept q d (walk q d k) forks hs s facts t i.origin a
        else false

def verifies (q : Context) (fn : Symbol) (f : Function) :=
  (q.layouts.lookup fn).any fun l =>
    walk q ⟨fn,f,l⟩ (min (q.code.length+1) 2048) 0 [] (initial f.params) [] f.body

def validates (q : Context) := q.db.all (fun (fn,f) => verifies q fn f)

def check (s : Selection) (wire : Bytes) : Bool := Id.run do
  let some db := source s | return false
  let some m := BIR.Generic.V31.decodeModule wire | return false
  let some ls := tables s db m | return false
  let some l := ls.lookup s.entry | return false
  return (db.lookup s.entry).isSome && l.layout.entry == m.entry && validates ⟨m.image.code,db,ls⟩

end Oath.Source.Control
