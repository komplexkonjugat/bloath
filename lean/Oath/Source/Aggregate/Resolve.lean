import Oath.Source.Aggregate.Terms

/- Reassociate typed events with the parser's original subexpressions.
   The environment supplied by the linker only renames nominal types.
   Ordering, discriminants, field indices, extents and trapping origins
   are determined here, without consulting blocks or instructions. -/
namespace Oath.Source.Aggregate
set_option backward.match.sparseCases false

abbrev Names := List (Idx × Nat)
private abbrev Read := StateT (List Step) Option

private def pop : Read Step := do
  let a::rest ← get | failure
  set rest
  return a

private def need (v : Option α) : Read α := do
  let some x := v | failure
  return x

private def bindName (id : Bytes) : Read Nat := do
  let .bind x ← pop | failure
  guard (x.name == spelling id)
  return x.slot

private def typed : Read Idx := do
  let .typed i ← pop | failure
  return i

private def wordWidth (ts : Types) (t : Idx) : Read Nat := do
  let v ← need (Scalar.scalarType ts t)
  return v.width

private def form (ts : Types) (t : Idx) : Read Form := do
  return (← need (byIndex ts t)).form

private inductive Place where
  | localId (i : Nat) (param : Bool)
  | field (i : Nat) (path : BIR.Generic.FieldPath)
  | index (i : Nat) (seq : Sequence) (atId : Nat → Term)

private structure Code where
  size : Nat
  atId : Nat → Term
  place : Option Place := none

private structure Typed extends Code where
  ty : Idx

private def Code.directRoot (a : Code) : Option Nat :=
  match a.place with
  | some (.localId i _) | some (.field i _) => some i
  | _ => none

-- A direct local or field path has no effects besides the read itself.
-- Use.Value can move even a Copy aggregate; Use.View cannot. Never
-- discard the effects of forming an index or evaluating a compound arg.
private def Code.directRead (a : Code) (mayMove : Bool) : Code :=
  match a.directRoot with
  | none => a
  | some i => {a with atId := fun o => {a.atId o with writes := if mayMove then [i] else []}}

private def trivial : Code := ⟨1,fun _ => unit,none⟩

private def series (vs : List Code) (o : Nat) : List Term := Id.run do
  let mut pos := o
  let mut items := []
  for v in vs do
    items := v.atId pos :: items
    pos := pos + v.size
  return items.reverse

private def build (op : Op) (items : List Code) : Code :=
  ⟨1+(items.map Code.size).sum,fun o => combine o op (series items (o+1)),none⟩

private def allocate (op : Nat → Op) (items : List Code) : Code :=
  ⟨1+(items.map Code.size).sum,fun o => intrinsic o (op o) (series items (o+1)),none⟩

-- Resolution numbers field subtrees by name. Evaluation still follows
-- the written order, and packing subsequently follows declaration order.
private def initializers (xs : List (Bytes × Code)) (o : Nat) : List Term :=
  let order := ordered (fun a b => decide (a.1.1 ≤ b.1.1)) xs.zipIdx
  let terms := series (order.map (·.1.2)) o
  (ordered (fun a b => a.1 ≤ b.1) ((order.map Prod.snd).zip terms)).map Prod.snd

private def sequence (ts : Types) (a : Typed) : Read (Nat × Sequence × Bool) := do
  let some (.localId i param) := a.place | failure
  let base ← form ts a.ty
  let staged := base matches .view _
  let ty ← match base with
    | .view t => form ts t
    | _ => pure base
  match ty with
  | .text => return (i,.text,false)
  | .vec t _ => return (i,.vec (← wordWidth ts t),false)
  | .slice t => return (i,.array ⟨← wordWidth ts t,.slice none⟩,staged)
  | .array t n =>
    let st := if param || staged then BIR.Generic.Storage.slice (some n) else .owned n
    return (i,.array ⟨← wordWidth ts t,st⟩,staged)
  | _ => failure

private def field (ts : Types) (ids : Names) (a : Typed) (k : Bytes) : Read Code := do
  let parent ← form ts a.ty
  if k == bytes "len" && (parent matches .slice .. | .text | .array .. | .view ..) then
    let (i,seq,staged) ← sequence ts a
    if let .array ⟨_,.slice (some n)⟩ := seq then
      return ⟨1+a.size,fun _ => constant (.word n),none⟩
    return ⟨1+a.size,fun o => access o i seq staged none,none⟩
  let .field t j ← pop | failure
  guard (a.ty == t)
  let f ← match parent with
    | .tuple .. => pure BIR.Generic.Form.tuple
    | .record .. => do pure (.record (← need (ids.lookup t)))
    | _ => failure
  let (i,p) ← match a.place with
    | some (.localId i _) => pure (i,[])
    | some (.field i p) => pure (i,p)
    | _ => failure
  let path := p ++ [(f,j)]
  return ⟨a.size+1,fun o =>
    ⟨[i],fun e s after k => (read i).run e s after fun u v =>
      perform o (.project path) [v] u k (some i),false,[],none⟩,some (.field i path)⟩

private def binary (ts : Types) (key : Bytes) (a b : Typed) : Read Code := do
  if (← form ts a.ty) == .text then
    guard (key == bytes "==")
    return build .same [a.toCode,b.toCode]
  let some (.number t) := Scalar.scalarType ts a.ty | failure
  let op ← need (Scalar.operator key t)
  let n := 1+a.size+b.size
  if a.ty == b.ty then return build (.calc op) [a.toCode,b.toCode]
  let some (.number u) := Scalar.scalarType ts b.ty | failure
  guard (isOp key ["<<",">>"] && !t.signed && !u.signed && u.bits < t.bits)
  return ⟨n,fun o => combine o (.calc op)
    [a.atId (o+1),unary o (.cast u t) (b.atId (o+1+a.size))],none⟩

private def assign (a b : Typed) : Read Code := do
  let .store dst ← pop | failure
  let some p := a.place | failure
  let n := 1+a.size+b.size
  let val := fun o => b.atId (o+1+a.size)
  match p with
  | .localId i _ =>
    guard (i == dst.slot)
    return ⟨n,fun o => bindLocal i (val o),none⟩
  | .field i path =>
    guard (i == dst.slot)
    return ⟨n,fun o => mutate o i (.update path) [val o],none⟩
  | .index i seq sub =>
    guard (i == dst.slot)
    if b.place.isSome then
      return ⟨n,fun o => mutate o i (.write seq) [sub (o+1)] (some (val o)),none⟩
    return ⟨n,fun o => mutate o i (.write seq) [sub (o+1),val o],none⟩

-- A sequence between lets occupies one block node. A final let
-- synthesizes a unit tail. A while body includes the recur expression.
private def blockCode (forced : Bool) (items : List (Bool × Code)) : Code := Id.run do
  -- A grouping block contributes neither a node nor a scope. Keep the
  -- place and its pending loads, including when the block is an index.
  if !forced then
    if let [(false,a)] := items then return a
  let mut group := false
  let mut n := 0
  let mut make := fun (_ : Nat) => unit
  for ((binding,a),j) in items.zipIdx do
    if binding then group := false
    else if !group && (forced || j+1 < items.length) then
      n := n+1
      group := true
    let start := n
    make := fun o => seq (make o) (a.atId (o+start))
    n := n + a.size
  if items.isEmpty || items.getLast?.any Prod.fst then n := n+1
  return ⟨n,fun o => scope (make o),none⟩

private def tagInfo (ts : Types) (ids : Names) (t : Idx) : Read (Nat × Nat) := do
  let p := (← need (byIndex ts t)).plan
  let tag ← need p.tag
  guard (p.variants.zipIdx.all fun (a,i) => a.discriminant == some i)
  return (← need (ids.lookup t),8*tag.size)

private def pattern (p : Pattern) : Read (Nat × List Nat) := do
  let .variant _ ps := p | failure
  let .arm _ j ← pop | failure
  let slots ← ps.mapM fun
    | .name k => bindName k
    | _ => failure
  return (j,slots)

private def matchCode (ts : Types) (ids : Names) (a : Typed)
    (arms : List (Nat × List Nat × Code)) : Read Code := do
  let (decl,w) ← tagInfo ts ids a.ty
  let n := 1+a.size+(arms.map (·.2.2.size)).sum
  let failureArm : Term := {uses := [],run := fun _ _ _ _ => .fail 8 none,stops := true}
  return ⟨n,fun o =>
    let bs := series (arms.map (·.2.2)) (o+1+a.size)
    let rows := (arms.zip bs).map fun ((tag,slots,_),b) => Arm.mk tag slots b
    casesOf o decl w (a.atId (o+1)) rows failureArm,none⟩

private def variant (ids : Names) (t j : Nat) (vs : List Code) : Read Code := do
  return build (.pack (.variant (← need (ids.lookup t)) j)) vs

private def literal (ts : Types) (t : Idx) (raw : Bytes) : Read Code := do
  if (← form ts t) == .text then
    guard (raw.head? == some 34 && raw.getLast? == some 34 && !raw.contains 92)
    return allocate (fun o => .literal o raw.tail.dropLast) []
  let ty ← need (Scalar.scalarType ts t)
  let n ← need (Scalar.constantBits raw ty)
  return ⟨1,fun _ => constant (.word n),none⟩

private def missingHint : Expr → Bool
  | .literal v => (literalForm v none).isNone
  | _ => false

-- Supply typing constraints only for demanded definitions. A variant
-- test types as a match. Only a value test needs Boolean arms. Recover the operation
-- and expression numbers from the unmodified syntax below.
private def shape : Nat → Expr → Option Expr
  | 0,_ => none
  | n+1,e => do
    let sub := shape n
    let args := fun (xs : List Argument) => xs.mapM fun (m,l,v) => do return (m,l,← sub v)
    match e with
    | .name _ | .literal _ | .variant _ => return e
    | .tuple xs => return .tuple (← xs.mapM sub)
    | .array xs => return .array (← xs.mapM sub)
    | .repeat x count => return .repeat (← sub x) count
    | .construct head fs none =>
      return .construct head (← fs.mapM fun (k,v) => do return (k,← sub v)) none
    | .call head xs => return .call head (← args xs)
    | .method a k gs xs =>
      return .method (← sub a) k gs (← args xs)
    | .index x i => return .index (← sub x) (← sub i)
    | .field x key => return .field (← sub x) key
    | .binary op a b => return .binary op (← sub a) (← sub b)
    | .assign op a b => return .assign op (← sub a) (← sub b)
    | .branch (.test a (.variant path ps)) y z =>
      guard (ps.all (· matches .wild))
      return .cases (← sub a) [(.variant path ps,none,← sub y),(.wild,none,← sub (z.getD (.tuple [])))]
    | .test a (.variant path ps) =>
      guard (ps.all (· matches .wild))
      return .cases (← sub a) [(.variant path ps,none,.literal (bytes "true")),
        (.wild,none,.literal (bytes "false"))]
    | .cases a arms =>
      return .cases (← sub a) (← arms.mapM fun (p,g,v) => do
        guard g.isNone
        return (p,none,← sub v))
    | .block es => return .block (← es.mapM sub)
    | .binding p t a false none => return .binding p t (← sub a) false none
    | .branch c y z => return .branch (← sub c) (← sub y) (← z.mapM sub)
    | .ret a => return .ret (← a.mapM sub)
    | .whileLoop c b => return .whileLoop (← sub c) (← sub b)
    | _ => none

private def prepare (c : Catalog) (q : Query) : Option Located := do
  let d ← c.resolve q
  let .function f := d.decl.item | return d
  guard (f.contracts.isEmpty && f.generics.isEmpty)
  let body ← shape maxDepth f.body
  return {d with decl := {d.decl with item := .function {f with body}}}

def elaborateSource (s : Selection) : Option Resolution := do
  let c ← s.index
  let (result,rs) ← (demand s.target s.entry).run (prepare c) 65536
  let p ← result
  guard (p.valid s.target s.entry)
  return ⟨p,rs⟩

private def recover (ts : Types) (ids : Names) : Nat → Expr → Bool → Bool → Read Typed
  | 0,_,_,_ => failure
  | fuel+1,e,hint,forced => do
    let sub := fun a h => recover ts ids fuel a h false
    let args := fun (xs : List Argument) => xs.mapM fun (m,label,v) => do
      guard (m == .view && label.isNone)
      return (← sub v true).toCode
    match e with
    | .literal raw =>
      let t ← typed
      return ⟨← literal ts t raw,t⟩
    | .array xs =>
      let vs ← xs.mapM fun a => do return (← sub a false).toCode
      let t ← typed
      match ← form ts t with
      | .array elem _ => return ⟨build (.array (← wordWidth ts elem)) vs,t⟩
      | .vec elem _ =>
        guard vs.isEmpty
        let w ← wordWidth ts elem
        return ⟨allocate (fun o => .empty o w) [],t⟩
      | _ => failure
    | .repeat x n =>
      let v ← sub x false
      let w ← wordWidth ts v.ty
      return ⟨⟨1+v.size,fun o => fill o w n (v.atId (o+1)),none⟩,← typed⟩
    | .construct _ fs none =>
      let vs ← fs.zipIdx.mapM fun ((_,v),j) => do
        let a ← sub v true
        let .field _ index ← pop | failure
        return (index,j,a.toCode)
      let t ← typed
      let d ← need (ids.lookup t)
      let fields := ordered (fun a b => a.1 ≤ b.1) vs
      guard (fields.map Prod.fst == List.range fs.length)
      let items := vs.map (·.2.2)
      return ⟨⟨1+(items.map Code.size).sum,fun o =>
        let terms := initializers ((fs.map fun p => spelling p.1).zip items) (o+1)
        ⟨terms.flatMap Term.uses,fun ex s after k =>
          operands ex after (fun u values =>
            match fields.mapM (fun a => byIndex values a.2.1) with
            | none => .outside
            | some vals => perform o (.pack (.record d)) vals u k) terms s,
            false,terms.flatMap Term.writes,none⟩,none⟩,t⟩
    | .call (.variant _) xs =>
      let .arm t j ← pop | failure
      return ⟨← variant ids t j (← args xs),← typed⟩
    | .variant _ =>
      let .arm t j ← pop | failure
      return ⟨← variant ids t j [],← typed⟩
    | .method (.name key) name _ xs =>
      if key == bytes "Vec" && isOp name ["filled","new"] then
        let vs ← args xs
        let t ← typed
        let .vec elem _ ← form ts t | failure
        let w ← wordWidth ts elem
        return ⟨allocate (fun o => if vs.isEmpty then .empty o w else .filled o w) vs,t⟩
      let c ← inner (recover ts ids fuel) e hint forced
      return ⟨c,← typed⟩
    | _ =>
      let c ← inner (recover ts ids fuel) e hint forced
      let t ← typed
      if e matches .name _ | .field .. then
        let small := (← form ts t) matches .unit | .boolean | .int .. | .float _
        return ⟨c.directRead (!small),t⟩
      return ⟨c,t⟩
where
  inner (recov : Expr → Bool → Bool → Read Typed) (e : Expr) (hint forced : Bool) : Read Code := do
    let sub := fun a h => recov a h false
    match e with
    | .name k =>
      let .load x ← pop | failure
      guard (x.name == spelling k)
      return ⟨1,fun _ => read x.slot,some (.localId x.slot x.viewParam)⟩
    | .tuple [] => return trivial
    | .tuple xs =>
      let vs ← xs.mapM fun a => do return (← sub a hint).toCode
      return build (.pack .tuple) vs
    | .field x key => field ts ids (← sub x false) key
    | .index x j =>
      let a ← sub x false
      let b ← sub j true
      let (i,seq,staged) ← sequence ts a
      let atIndex := fun o => b.atId (o+1+a.size)
      -- Assignment evaluates atIndex eagerly. Only a value operand
      -- can carry the pending chain across its siblings.
      return ⟨1+a.size+b.size,fun o => access o i seq staged (some (atIndex o)) b.directRoot,
        some (.index i seq atIndex)⟩
    | .method a key [] [] =>
      let u ← sub a false
      if key == bytes "len" then
        let (i,seq,staged) ← sequence ts u
        return ⟨1+u.size,fun o => access o i seq staged none,none⟩
      let some (.number t) := Scalar.scalarType ts u.ty | failure
      guard ((bytes "to_").isPrefixOf key)
      let some (.int w signed) := primitive (key.drop 3) | failure
      return ⟨1+u.size,fun o => unary o (.cast t ⟨w,signed⟩) (u.atId (o+1)),none⟩
    | .method a key [] [(.view,none,b)] =>
      let u ← sub a false
      let v ← sub b true
      let arg := fun o => v.atId (o+1+u.size)
      let n := 1+u.size+v.size
      if let some op := Scalar.wrapMethod key then
        let some (.number t) := Scalar.scalarType ts u.ty | failure
        guard (u.ty == v.ty)
        return ⟨n,fun o => intrinsic o (.calc (.binary t op)) [u.atId (o+1),arg o],none⟩
      let (i,seq,staged) ← sequence ts u
      if key == bytes "byte" then return ⟨n,fun o => access o i seq staged (some (arg o)),none⟩
      let .vec w := seq | failure
      let .store dst ← pop | failure
      guard (dst.slot == i && isOp key ["push","truncate"])
      let op := if key == bytes "push" then Op.push w else .truncate w
      return ⟨n,fun o => mutate o i op [arg o],none⟩
    | .binary op a b =>
      let h := hint && !isOp op ["<",">","<=",">=","==","!="]
      if !h && missingHint a then
        let right ← sub b false
        return ← binary ts op (← sub a true) right
      let left ← sub a h
      binary ts op left (← sub b (!isOp op ["<<",">>"] || missingHint b))
    | .assign op a b =>
      guard (op == bytes "=")
      let left ← sub a false
      assign left (← sub b true)
    | .call _ xs =>
      let vs ← xs.mapM fun (m,label,v) => do
        guard (m == .view && label.isNone)
        return (← sub v true).directRead false
      let .call sig ← pop | failure
      return ⟨1+(vs.map Code.size).sum,fun o => invoke o sig.symbol (series vs (o+1)),none⟩
    | .test x (.variant ..) =>
      let a ← sub x false
      let .arm t j ← pop | failure
      guard (t == a.ty)
      let .boolean ← form ts (← typed) | failure
      let .boolean ← form ts (← typed) | failure
      let (d,w) ← tagInfo ts ids t
      return ⟨1+a.size,fun o =>
        casesOf o d w (a.atId (o+1)) [⟨j,[],constant (.word 1)⟩] (constant (.word 0)),none⟩
    | .cases x arms =>
      let a ← sub x false
      let bs ← arms.mapM fun (p,_,v) => do
        let (j,slots) ← pattern p
        return (j,slots,(← sub v hint).toCode)
      matchCode ts ids a bs
    | .block es =>
      let items ← es.zipIdx.mapM fun (v,j) => do
        let a ← sub v (hint && j+1 == es.length)
        return (v matches .binding ..,a.toCode)
      return blockCode forced items
    | .binding .wild ty v false none =>
      let a ← sub v ty.isSome
      return ⟨1+a.size,fun o => seq (a.atId (o+1)) unit,none⟩
    | .binding (.name k) ty v false none =>
      let a ← sub v ty.isSome
      let i ← bindName k
      return ⟨1+a.size,fun o => bindLocal i (a.atId (o+1)),none⟩
    | .branch (.test x (.variant ..)) y n =>
      let a ← sub x false
      let .arm t j ← pop | failure
      guard (t == a.ty)
      let (d,w) ← tagInfo ts ids t
      let yes ← sub y hint
      let no ← sub (n.getD (.tuple [])) hint
      return ⟨2+a.size+yes.size+no.size,fun o =>
        let tag := combine (o+1) (.tag d w) [a.atId (o+2)]
        branch tag (yes.atId (o+2+a.size)) (no.atId (o+2+a.size+yes.size)) (some j),none⟩
    | .branch c y n =>
      let cond ← sub c true
      let yes ← sub y hint
      let no ← match n with
        | some a => do pure (← sub a hint).toCode
        | none => pure trivial
      return ⟨1+cond.size+yes.size+no.size,fun o => branch (cond.atId (o+1))
        (yes.atId (o+1+cond.size)) (no.atId (o+1+cond.size+yes.size)),none⟩
    | .ret (some a) =>
      let v ← sub a true
      return ⟨1+v.size,fun o => returning (v.atId (o+1)),none⟩
    | .whileLoop c body =>
      let test ← sub c true
      let v ← recov body true true
      return ⟨5+test.size+v.size,fun o => whileLoop o (test.atId (o+2)) (v.atId (o+2+test.size)),none⟩
    | _ => failure

private def definition (ts : Types) (ids : Names) (b : Body) (f : Source.Function) : Read Function := do
  for (p,i) in b.sig.inputs.zipIdx do
    guard (p.mode == .view && (← bindName p.name) == i)
  let locals := b.steps.filterMap fun
    | .bind x => some x
    | _ => none
  let owners := drops ts locals.reverse
  let v ← recover ts ids maxDepth f.body true false
  return ⟨b.sig.inputs.length,owners,v.atId 0⟩

def source (s : Selection) (p : Source.Program) (ids : Names) : Option Program := do
  let c ← s.index
  p.bodies.mapM fun b => do
    let d ← c.resolve (.root b.sig.symbol)
    let .function f := d.decl.item | none
    let events := b.steps.filter fun
      | .bind _ | .load _ | .store _ | .take _ | .typed _ | .arm .. | .field .. | .call _ => true
      | _ => false
    let (a,[]) ← definition p.types ids b f events | none
    return (b.sig.symbol,a)

/- The mixed integer/array fragment shares the same expression reader.
   Extend the traversal at sequence points, preserving the original
   preorder, including the implicit read and operator in a compound store.
   The ordinary operand reader handles pending indexed places here too.
   The linked validator checks each operation in that source order. -/
private def mixed (ts : Types) (ids : Names) :
    Nat → Expr → Bool → Bool → Read Typed
  | 0,_,_,_ => failure
  | fuel+1,e,hint,forced => do
    let sub := fun a h => mixed ts ids fuel a h false
    match e with
    | .binary op a b =>
      let h := hint && !isOp op ["<",">","<=",">=","==","!="]
      let (l,r) ← if !h && missingHint a then do
          let r ← sub b false
          pure (← sub a true,r)
        else do
          let l ← sub a h
          pure (l,← sub b (!isOp op ["<<",">>"] || missingHint b))
      if isOp op ["&&","||"] then
        let either := op == bytes "||"
        let skip := constant (.word either.toNat)
        return ⟨⟨1+l.size+r.size,fun o =>
          let y := branch (r.atId (o+1+l.size)) (constant (.word 1)) (constant (.word 0))
          let x := l.atId (o+1)
          if either then branch x skip y else branch x y skip,none⟩,← typed⟩
      return ⟨← binary ts op l r,← typed⟩
    | .assign op a b =>
      let l ← sub a false
      let r ← sub b true
      if op == bytes "=" then return ⟨← assign l r,← typed⟩
      let some (.localId i _) := l.place | failure
      let .store dst ← pop | failure
      guard (dst.slot == i)
      let v ← binary ts op.dropLast l r
      return ⟨⟨2+v.size,fun o => bindLocal i (v.atId (o+2)),none⟩,← typed⟩
    | .block es =>
      let items ← es.zipIdx.mapM fun (v,j) => do
        let a ← sub v (hint && j+1 == es.length)
        return (v matches .binding ..,a.toCode)
      return ⟨blockCode forced items,← typed⟩
    | .binding (.name k) ty v false none =>
      let a ← sub v ty.isSome
      let i ← bindName k
      return ⟨⟨1+a.size,fun o => bindLocal i (a.atId (o+1)),none⟩,← typed⟩
    | .branch c y n =>
      let cond ← sub c true
      let yes ← sub y hint
      let no ← match n with
        | some a => do pure (← sub a hint).toCode
        | none => pure trivial
      return ⟨⟨1+cond.size+yes.size+no.size,fun o => branch (cond.atId (o+1))
        (yes.atId (o+1+cond.size)) (no.atId (o+1+cond.size+yes.size)),none⟩,← typed⟩
    | .whileLoop c body =>
      let test ← sub c true
      let v ← mixed ts ids fuel body true true
      return ⟨⟨5+test.size+v.size,fun o =>
        whileLoop o (test.atId (o+2)) (v.atId (o+2+test.size)),none⟩,← typed⟩
    | _ => recover ts ids (fuel+1) e hint forced

private def clause (o kind : Nat) (a : Code) :=
  branch (a.atId o) unit {uses := [],run := fun _ _ _ _ => .fail kind (some o),stops := true}

private def contracted (ts : Types) (ids : Names)
    (b : Body) (f : Source.Function) : Read Function := do
  for (p,i) in b.sig.inputs.zipIdx do
    guard (p.mode == .view && (← bindName p.name) == i)
  let sub := fun v => mixed ts ids maxDepth v true false
  let mut o := 0
  let mut pre := []
  let mut post := []
  for c in f.orderedContracts do
    match c with
    | .requires cond =>
      let test ← sub cond
      pre := clause o 4 test.toCode :: pre
      o := o+test.size
    | .ensures key cond =>
      let slot ← key.mapM bindName
      let test ← sub cond
      post := (slot,clause o 5 test.toCode) :: post
      o := o+test.size
  let body := pre.reverse.foldr seq ((← sub f.body).atId o)
  let term : Term := ⟨body.uses,fun e s after k =>
    let finish : Cont := fun u v =>
      post.reverse.foldr (fun (slot,check) rest w =>
        let env := match slot with | none => w | some i => put w i v
        check.run e env [] fun _ _ => rest w) (fun w => k w v) u
    body.run {e with ret := finish} s after finish,false,body.writes,none⟩
  return ⟨b.sig.inputs.length,[],term⟩

def mixedSource (s : Selection) (p : Source.Program) (ids : Names) :
    Option Program := do
  let c ← s.index
  guard (p.types.all fun ty => !ty.plan.drop && (ty.form matches
    .unit | .boolean | .int .. | .array .. | .slice ..))
  p.bodies.mapM fun b => do
    let d ← c.resolve (.root b.sig.symbol)
    let .function f := d.decl.item | none
    guard f.generics.isEmpty
    let events := b.steps.filter fun
      | .bind _ | .load _ | .store _ | .take _ | .typed _ | .call _ => true
      | _ => false
    let (a,[]) ← contracted p.types ids b f events | none
    return (b.sig.symbol,a)

end Oath.Source.Aggregate
