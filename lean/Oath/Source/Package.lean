import Oath.Source.Exact
import Oath.Ground.Gate

/- The consumer chooses the package graph, source paths and entry. Package
   descriptors are separate from the sorted module bytes in the ground key.
   Never interpret a producer's list of "used" definitions as that graph. -/
namespace Oath.Source
set_option backward.match.sparseCases false

def spelling (x : Bytes) := if (bytes "r#").isPrefixOf x then x.drop 2 else x
def pathOf (p : Path) := p.map spelling

structure Symbol where
  package : Bytes
  path : Path
  deriving DecidableEq

-- Part of each demanded declaration, so replay also pins the effect of
-- incoming manifest edges from outside the selected source closure.
structure Authority where
  isRoot : Bool
  isExternal : Bool
  allowFfi : Bool
  deriving DecidableEq

structure Origin where
  package : Bytes
  file : String
  ns : Path
  authority : Authority
  deriving DecidableEq

structure Located where
  origin : Origin
  symbol : Symbol
  decl : Decl

structure Package where
  root : Bytes
  name : Bytes
  deps : List Bytes
  -- The descriptor-free, standalone module is local with no FFI grant.
  authority : optParam Authority ⟨true,false,false⟩
  deriving DecidableEq

abbrev Files := List (String × Bytes)

-- Stay on structural list operations throughout the constructive
-- export, including table lookups and the bytewise ordering of paths.
def byIndex : List α → Nat → Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => byIndex xs n

def ordered (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldr insert []
where
  insert (x : α) : List α → List α
    | [] => [x]
    | y::ys => if le x y then x::y::ys else y :: insert x ys

private def pathLE : Bytes → Bytes → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => if x == y then pathLE xs ys else x < y

private def quoted : Expr → Option Bytes
  | .literal (34 :: rest) => do
    guard (rest.getLast? == some 34 && rest.length > 1 && !rest.contains 92 &&
      !rest.contains 36 && !rest.contains 47)
    return rest.dropLast
  | _ => none

private def dependency : Expr → Option (Bytes × Bool)
  | .construct (.name id) fs none => do
    guard (id == bytes "Dep" && fs.all fun f => ["name","version","path","allow_ffi"].any (bytes · == f.1))
    let grant ← match fs.lookup (bytes "allow_ffi") with
      | none => pure false
      | some (.literal b) => do
        guard (b == bytes "true" || b == bytes "false")
        pure (b == bytes "true")
      | _ => none
    return (← quoted (← fs.lookup (bytes "name")),grant)
  | _ => none

-- Blood accepts a direct Ffi block or an explicit Some. Only the
-- symbols form of the native link specification is supported here.
private def ffiBlock (e : Expr) : Option Bool := do
  let .construct (.name k) fs none := e | none
  guard (k == bytes "Ffi")
  for (field,v) in fs do
    let .array xs := v | none
    guard (field == bytes "symbols" && xs.all (fun x => (quoted x).isSome))
  return true

private def declaresFfi : Option Expr → Option Bool
  | none => some false
  | some (.variant k) => do guard (k == bytes "None"); return false
  | some (.construct (.variant k) [(field,v)] none) => do
    guard (k == bytes "Some" && field == bytes "value")
    ffiBlock v
  | some e => ffiBlock e

private def validPath (p : Bytes) : Bool :=
  p.length ≤ 4096 && scan [] p
where
  good (rev : Bytes) := !rev.isEmpty && rev != [46] && rev != [46,46]
  scan : Bytes → Bytes → Bool
    | part,[] => good part
    | part,47::rest => good part && scan [] rest
    | part,x::rest => x != 92 && x != 0 && scan (x::part) rest

structure Descriptor where
  root : Bytes
  name : Bytes
  deps : List Bytes
  ffiDeps : List Bytes
  hasFfi : Bool

-- validPath already excludes backslashes, empty components, "." and "..".
private def Descriptor.external (p : Descriptor) : Bool :=
  let tag := bytes ".blood/pkgs/"
  (p.root.take tag.length).map (fun c => if 65 ≤ c && c ≤ 90 then c+32 else c) == tag

def descriptor (path : String) (input : Bytes) : Option Descriptor := do
  let p := bytes path
  let file := bytes "package.blood"
  guard (validPath p && (p == file || (47::file).isSuffixOf p))
  let .package (.construct (.name head) fs none) ← parse input | none
  guard (head == bytes "Package" && fs.all fun f =>
    ["name","version","toolchain","deps","ffi","caps","description","license"].any (bytes · == f.1))
  if let some pin := fs.lookup (bytes "toolchain") then guard ((← quoted pin) == bytes "0.0.29")
  let name ← quoted (← fs.lookup (bytes "name"))
  let edges ← match fs.lookup (bytes "deps") with
    | none => pure []
    | some (.array items) => items.mapM dependency
    | _ => none
  let deps := edges.map Prod.fst
  guard (deps.eraseDups.length == deps.length && name != bytes "std")
  return ⟨p.take (p.length-file.length),name,deps,(edges.filter Prod.snd).map Prod.fst,
    ← declaresFfi (fs.lookup (bytes "ffi"))⟩

private def reachable (graph : List Descriptor) (starts : List Bytes)
    (edges : Descriptor → List Bytes) : List Bytes := Id.run do
  let mut seen := starts
  for _ in graph do
    let children := (graph.filter fun p => seen.contains p.name).flatMap edges
    seen := (seen ++ children).eraseDups
  return seen

-- Only direct manifest edges authorize name lookup. Transitive edges
-- determine the set of frozen source files, including constant-only files.
def packages (descriptors : Files) (root : Bytes) : Option (List Package) := do
  let graph ← descriptors.mapM fun (file,b) => descriptor file b
  let names := graph.map Descriptor.name
  guard (names.contains root && names.eraseDups.length == names.length &&
    (graph.map Descriptor.root).eraseDups.length == graph.length)
  let mut done := []
  for _ in graph do
    let ready := graph.filter fun p => p.deps.all done.contains
    done := ready.map Descriptor.name
  guard (done.length == graph.length)
  -- Compute Blood's program roots and FFI reachability on the *whole*
  -- workspace. Selecting a library as the entry cannot promote its main.
  let incoming := graph.flatMap Descriptor.deps
  let roots := (graph.filter fun p =>
    !p.external && (p.root.isEmpty || !incoming.contains p.name)).map Descriptor.name
  let ffi := reachable graph roots Descriptor.ffiDeps
  let reached := reachable graph [root] Descriptor.deps
  return (graph.filter fun p => reached.contains p.name).map fun p =>
    ⟨p.root,p.name,p.deps,⟨roots.contains p.name,p.external,p.hasFfi && ffi.contains p.name⟩⟩

structure Catalog where
  graph : List Package
  rows : List Located

def canonical (files : Files) : Files :=
  ordered (fun x y => pathLE (bytes x.1) (bytes y.1)) files

def declarations (owner : Package) (file : String) (items : List Top) : List Located := Id.run do
  let mut ns := []
  let mut rows := []
  for i in items do
    match i with
    | .scope p => ns := pathOf p
    | .decl d =>
      if d.item matches .test .. then continue
      let written := pathOf d.name
      let full := if written.length == 1 then ns ++ written else written
      rows := Located.mk ⟨owner.name,file,ns,owner.authority⟩ ⟨owner.name,full⟩ d :: rows
  return rows.reverse

def catalog (graph : List Package) (files : Files) : Option Catalog := do
  guard (!files.isEmpty && files.length ≤ 4096 &&
    (files.map (bytes ·.1)).eraseDups.length == files.length &&
    (files.map (·.2.length)).sum ≤ 16 * 1024 * 1024)
  let mut rows := []
  for (file,b) in canonical files do
    let path := bytes file
    guard (validPath path && (bytes ".blood").isSuffixOf path)
    let [p] := graph.filter (fun p => p.root.isPrefixOf path) | none
    let .module items ← parse b | none
    -- Blood rejects an omitted refinement rule while loading the file,
    -- even if the entry never mentions the declaration.
    guard (!items.any fun item => item matches .decl ⟨_,_,_,.alias _ none⟩)
    rows := (declarations p file items).reverse ++ rows
  return ⟨graph,rows.reverse⟩

inductive Query where
  | root (entry : Symbol)
  | use (caller : Origin) (written : Path)
  deriving DecidableEq

private def visible (caller : Origin) (short : Bool) (graph : List Package) (d : Located) : Bool :=
  if caller.package == d.origin.package then
    d.decl.vis != .priv || (caller.ns == d.origin.ns && bytes caller.file == bytes d.origin.file)
  else !short && d.decl.vis == .pub && graph.any fun p =>
    p.name == caller.package && p.deps.contains d.origin.package

-- Try the lexical namespace before the absolute spelling, even for
-- qualified paths. An ambiguous lexical hit cannot fall back to a
-- different declaration. Multi-component std paths are always absolute.
def Query.select (q : Query) (c : Catalog) : Located → Bool :=
  match q with
  | .root entry => fun d => decide (d.symbol = entry)
  | .use caller path =>
    let short := path.length == 1
    let atPath := fun name (d : Located) =>
      d.symbol.path == name && visible caller short c.graph d
    let relative := atPath (caller.ns ++ path)
    if (short || path.head? != some (bytes "std")) && c.rows.any relative then relative
    else atPath path

abbrev Index := Query → Option Located

def Catalog.resolve (c : Catalog) (q : Query) : Option Located := do
  let [d] := c.rows.filter (q.select c) | none
  -- Dotted companion declarations need a companion owner. They cannot
  -- silently become free functions in the enclosing namespace.
  guard (d.decl.name.length == 1 || d.symbol.path.dropLast == d.origin.ns)
  return d

-- A lookup is the *only* way the elaborator can inspect the rest of the
-- program. A suspended continuation cannot enumerate unrelated declarations,
-- depend on their count for fuel, or accept a missing definition.
inductive Demand (α : Type) where
  | done (value : α)
  | read (key : Query) (resume : Located → Demand α)

def Demand.thenDo (f : α → Demand β) : Demand α → Demand β
  | .done a => f a
  | .read q k => .read q fun d => (k d).thenDo f

instance : Monad Demand where
  pure := .done
  bind x f := x.thenDo f

abbrev Reads := List (Query × Located)

def Demand.run (db : Index) : Nat → Demand α → Option (α × Reads)
  | _, .done x => some (x,[])
  | 0, .read .. => none
  | n+1, .read q k => do
    let d ← db q
    let (a,rows) ← run db n (k d)
    return (a,(q,d)::rows)

theorem selected {c : Catalog} {q : Query} {d : Located} (h : c.resolve q = some d) :
    c.rows.filter (q.select c) = [d] := by
  unfold Catalog.resolve at h
  split at h <;> try contradiction
  rename_i a ha
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj e
  exact ha

theorem resolve_unique {c : Catalog} {q : Query} {x y : Located}
    (h : c.resolve q = some x) (m : y ∈ c.rows) (s : q.select c y = true) : y = x := by
  have mem := List.mem_filter.mpr ⟨m,s⟩
  rw [selected h] at mem
  exact List.mem_singleton.mp mem

theorem Demand.replay {db : Index} {n : Nat} {t : Demand α} {x : α} {rs : Reads}
    (h : t.run db n = some (x,rs)) :
    (∀ r ∈ rs, db r.1 = some r.2) ∧
    ∀ other : Index, (∀ r ∈ rs, other r.1 = db r.1) → t.run other n = some (x,rs) := by
  induction n generalizing t rs with
  | zero =>
    cases t with
    | done => cases Option.some.inj h; exact ⟨by simp,fun _ _ => rfl⟩
    | read => contradiction
  | succ n ih =>
    cases t with
    | done => cases Option.some.inj h; exact ⟨by simp,fun _ _ => rfl⟩
    | read q k =>
      rw [run] at h
      obtain ⟨d,hd,r⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨a,rows⟩,ht,e⟩ := Option.bind_eq_some_iff.mp r
      cases Option.some.inj e
      obtain ⟨bound,again⟩ := ih ht
      constructor
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | m
        · exact hd
        · exact bound r m
      · intro other same
        have eq : other q = some d := (same (q,d) (List.mem_cons_self ..)).trans hd
        have tail := again other fun r m => same r (List.mem_cons_of_mem _ m)
        rw [run,eq]
        exact Option.bind_eq_some_iff.mpr ⟨d,rfl,
          Option.bind_eq_some_iff.mpr ⟨_,tail,rfl⟩⟩

end Oath.Source
