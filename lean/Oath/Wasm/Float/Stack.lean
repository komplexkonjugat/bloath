import Oath.Wasm.Float.Paths

/- The ABI carries raw words in i64 locals. Reinterpret only at the
   operation. In particular crossing a call boundary never converts a
   floating argument to a host-language number. -/
namespace Oath.Wasm.Structural.Float
open BIR.Generic (FP Produced)
open Linear (Seq raw_bits flag_bits)
open Heap (Atom Known)
set_option backward.match.sparseCases false

def bits (f : FP) (n : Nat) := word (floatType f) n
def wrap (ts : Types := []) : Seq := [(.numeric 0xa7,.i64::ts)]
def extend (ts : Types := []) : Seq := [(.numeric 0xad,.i32::ts)]
def unpack (f : FP) (ts : Types := []) : Seq :=
  match f with
  | .f32 => wrap ts ++ [(.numeric 0xbe,.i32::ts)]
  | .f64 => [(.numeric 0xbf,.i64::ts)]
def pack (f : FP) (ts : Types := []) : Seq :=
  match f with
  | .f32 => [(.numeric 0xbc,.f32::ts)] ++ extend ts
  | .f64 => [(.numeric 0xbd,.f64::ts)]
def read (f : FP) (x : Atom) (ts : Types := []) := x.read ts ++ unpack f ts
def save (i : Nat) : Seq := [(.localSet i,[.i64])]

variable {c : Site} {ls : Locals} {xs ys : Stack} {f : FP} {a b k i n : Nat}
  {x : Atom} {v t : Val} {code : Seq}

theorem room (h : a < 2^f.width) : a < 2^64 := by
  cases f
  · exact Nat.lt_trans h (by decide)
  · exact h

theorem bit_value (h : a < 2^f.width) : (bits f a).bits = a := by
  cases f <;> exact Nat.mod_eq_of_lt h

theorem chosen (lt : a < 2^f.width) (h : Produced f a b) : b < 2^f.width :=
  h.elim (fun eq => eq ▸ lt) (fun q => q.2.1)

theorem load (h : Known c ls n x a) : Exact c ls xs (x.read (types xs)) ls (raw a::xs) := by
  cases x with
  | lit => cases h.2; exact .pure (fun _ => literal_word h.1)
  | localAt => exact .pure (fun _ => get_word h.2.2.1 h.2.2.2)

theorem write (ty : c.ty i = some .i64) : Exact c ls [raw a] (save i) (put ls i (raw a)) [] :=
  .one (fun e => e.update ty _) (fun _ => set_word ty)

theorem Exact.wrap (h : a < 2^64) :
    Exact c ls (raw a::xs) (wrap (types xs)) ls (flag a::xs) := by
  apply pure
  intro rest
  change some (Plan.tick (c.atOps ls [] rest (flag (raw a).bits::xs))) = _
  rw [raw_bits h]

theorem Exact.extend (h : a < 2^32) :
    Exact c ls (flag a::xs) (extend (types xs)) ls (raw a::xs) := by
  apply pure
  intro rest
  change some (Plan.tick (c.atOps ls [] rest (raw (flag a).bits::xs))) = _
  rw [flag_bits h]

theorem Exact.unpack (h : a < 2^f.width) :
    Exact c ls (raw a::xs) (unpack f (types xs)) ls (bits f a::xs) := by
  cases f with
  | f32 =>
    refine (wrap (room (f := .f32) h)).seq (.pure ?_)
    intro rest
    change some (Plan.tick (c.atOps ls [] rest (bits .f32 (flag a).bits::xs))) = _
    rw [flag_bits h]
  | f64 =>
    apply pure
    intro rest
    change some (Plan.tick (c.atOps ls [] rest (bits .f64 (raw a).bits::xs))) = _
    rw [raw_bits h]

theorem Exact.pack (h : a < 2^f.width) :
    Exact c ls (bits f a::xs) (pack f (types xs)) ls (raw a::xs) := by
  cases f with
  | f32 =>
    refine Exact.seq (.pure ?_) (.extend h)
    intro rest
    change some (Plan.tick (c.atOps ls [] rest (flag (bits .f32 a).bits::xs))) = _
    rw [bit_value h]
  | f64 =>
    apply pure
    intro rest
    change some (Plan.tick (c.atOps ls [] rest (raw (bits .f64 a).bits::xs))) = _
    rw [bit_value h]

theorem read_float (h : Known c ls n x a) (lt : a < 2^f.width) :
    Exact c ls xs (read f x (types xs)) ls (bits f a::xs) :=
  (load h).seq (.unpack lt)

theorem unary {op : Nat} (eff : Numeric.effect op = some (Numeric.unary v t))
    (eq : Numeric.one op (word v a).bits = .exact b) :
    Exact c ls (word v a::xs) [(.numeric op,v::types xs)] ls (word t b::xs) := by
  apply Exact.pure
  intro rest
  let cur : Cursor := ⟨store c.m,result,c.frame ls rest (word v a::xs),[]⟩
  change cur.perform (.numeric op) = _
  delta Cursor.perform effect
  dsimp only
  rw [eff]
  suffices cur.calculate (Numeric.unary v t) xs (Numeric.one op (word v a).bits) =
      some (.tick (c.atOps ls [] rest (word t b::xs))) by cases v <;> exact this
  rw [eq]
  cases v <;> cases t <;> rfl

def cursor (c : Site) (ls : Locals) (rest : List Instr) (xs : Stack) : Cursor :=
  ⟨store c.m,result,c.frame ls rest xs,[]⟩

theorem produce {op : Instr} (small : a < 2^f.width)
    (emit : ∀ rest, dispatch (c.atOps ls [] (op::rest) xs) =
      some (.produce (cursor c ls rest ys) f (floatType f) a)) :
    Runs c ls xs [(op,types xs)] (ResultLane f (requirements op xs f 0) a)
      (fun _ => ls) (fun b => bits f b::ys) := by
  refine ⟨fun e _ _ => e,?_⟩
  intro rest e ok after
  have before : c.ready (op::rest) (types xs) := (Bool.and_eq_true_iff.mp ok).1
  have next := e.typed (xs := bits f a::ys) (after a (.inl rfl))
  have lt : a < 2^(floatType f).width := by cases f <;> exact small
  have issued : issue (c.atOps ls [] (op::rest) xs) =
      some (.produce (cursor c ls rest ys) f (floatType f) a) := by
    rw [issue,ite_eq_left (e.typed (xs := xs) before)]
    exact Option.filter_eq_some_iff.mpr ⟨emit rest,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,next⟩,decide_eq_true lt⟩⟩
  refine ⟨before,Covers.step ⟨_,_,issued,.produced ((scalar_choice f small).mpr (.inl rfl))⟩ ?_⟩
  intro t
  apply (produce_iff issued).trans
  exact exists_congr fun _ => and_congr_left' (scalar_choice f small)

theorem arithmetic1 {op : Nat} (eff : Numeric.effect op = some (Numeric.unary v (floatType f)))
    (eq : Numeric.one op (word v a).bits = .arithmetic f b) (small : b < 2^f.width) :
    Runs c ls (word v a::xs) [(.numeric op,v::types xs)]
      (ResultLane f (scalarInput v (word v a).bits) b) (fun _ => ls) (fun z => bits f z::xs) := by
  have rule : requirements (.numeric op) (word v a::xs) f 0 = scalarInput v (word v a).bits := by
    delta requirements; dsimp only; rw [eff]; rfl
  rw [← rule]
  apply produce small
  intro rest
  let cur := cursor c ls rest (word v a::xs)
  change cur.perform (.numeric op) = _
  delta Cursor.perform effect
  dsimp only
  rw [eff]
  suffices cur.calculate (Numeric.unary v (floatType f)) xs (Numeric.one op (word v a).bits) =
      some (.produce (cursor c ls rest xs) f (floatType f) b) by cases v <;> exact this
  rw [eq]; rfl

theorem arithmetic2 {op z : Nat}
    (eff : Numeric.effect op = some (Numeric.binary (floatType f) (floatType f)))
    (eq : Numeric.two op (bits f a).bits (bits f b).bits = .arithmetic f z)
    (lt : z < 2^f.width) :
    Runs c ls (bits f b::bits f a::xs) [(.numeric op,floatType f::floatType f::types xs)]
      (ResultLane f (canonicalPair f (bits f a).bits (bits f b).bits) z)
      (fun _ => ls) (fun v => bits f v::xs) := by
  have rule : requirements (.numeric op) (bits f b::bits f a::xs) f 0 =
      canonicalPair f (bits f a).bits (bits f b).bits := by
    delta requirements; dsimp only; rw [eff]; rfl
  rw [← rule]
  apply produce lt
  intro rest
  let cur := cursor c ls rest (bits f b::bits f a::xs)
  change cur.perform (.numeric op) = _
  delta Cursor.perform effect
  dsimp only
  rw [eff]
  suffices cur.calculate (Numeric.binary (floatType f) (floatType f)) xs
      (Numeric.two op (bits f a).bits (bits f b).bits) =
      some (.produce (cursor c ls rest xs) f (floatType f) z) by cases f <;> exact this
  rw [eq]; rfl

end Oath.Wasm.Structural.Float
