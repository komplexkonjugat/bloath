import OathKernel.Unsigned

/- These are reductions of normalized read-only operations. The subject
   keeps the two operations, typed admission and observation separate
   from the residual sequent. There is no linked-code or ABI premise
   discharged by the normalization step. -/
namespace OathKernel.Structured
open Synth Boundary
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

inductive Slice where | gif | nibble | report | pattern | ascii | flag | le | be
def slices := [Slice.gif,.nibble,.report,.pattern,.ascii,.flag,.le,.be]

def field (i : Nat) : Plan := .test ⟨true,false,i,i+1,i⟩
def pair (i : Nat) : Plan := .both (field i) (.test ⟨true,true,i,i+1,i+1⟩)
def forkTest (b : Bool) : Plan := .test ⟨false,b,2,3,if b then 3 else 2⟩
def strictWarning (s w : Bool) := mux s false w (s && w)

def plan : Slice → Plan
  | .gif => .both (field 2) (.both (mux false false true false)
      (.both (mux false true true true) (mux true false true true)))
  | .nibble => .both (.both (forkTest false) (forkTest true)) (pair 1)
  | .report => .both (.both (field 2) (field 3)) (.both (field 4) (square strictWarning))
  | .pattern => .both (mux false false false false)
      (.both (mux false true false true) (mux true false false false))
  | .ascii | .flag => lanes
  | .le | .be => pair 2

def arity : Slice → Nat
  | .gif | .nibble | .le | .be => 2
  | .report => 4
  | _ => 0

def goal (k : Slice) (compact : Bool) : Goal :=
  if compact then .column false (plan k).pairs else .selectors (arity k) (plan k)

theorem projection {i : Nat} (h : (field i).valid) (f : Nat → α) :
    (f i,f (i+1)).1 = f i := congrArg f h

def prefixOK (get : Nat → Option UInt8) :=
  decide (get 0 = some 71 ∧ get 1 = some 73 ∧ get 2 = some 70 ∧ get 3 = some 56)

def sigRef (n : Nat) (get : Nat → Option UInt8) :=
  if n < 6 then false else
    prefixOK get && (decide (get 4 = some 55) || decide (get 4 = some 57)) && decide (get 5 = some 97)

def sigNew (n : Nat) (get : Nat → Option UInt8) (alt : UInt8) :=
  if n < 6 then false else
    let b := get 4
    prefixOK get && (if decide (b = some 55) then true else decide (b = some alt)) &&
      decide (get 5 = some 97)

theorem is_gif (ok : (plan .gif).valid) {o : Object} {v : View} (live : ready o v) :
    sigRef v.len (read o v) = sigNew v.len (read o v) 57 ∧
    ((∀ get, sigRef v.len get = false ∧ sigNew v.len get 57 = false) ∨
      ∀ i, i < 6 → ∃ b, read o v i = some b ∧ position o.bytes (v.start+i) = some b) := by
  by_cases short : v.len < 6
  · exact ⟨by simp [sigRef,sigNew,short],.inl (fun _ => by simp [sigRef,sigNew,short])⟩
  refine ⟨?_,.inr (fun i lt => stable live (Nat.lt_of_lt_of_le lt (Nat.le_of_not_gt short)))⟩
  let f := fun j => read o v (j+2)
  have same : (read o v 4,read o v 5).1 = read o v 4 := projection (i := 2) ok.1 f
  have law (x : Option UInt8) :
      (if decide (x = some 55) then true else decide (x = some 57)) =
        (decide (x = some 55) || decide (x = some 57)) := by
    apply select
    cases a : decide (x = some 55) <;> cases b : decide (x = some 57)
    · exact ok.2.1
    · exact ok.2.2.1
    · exact ok.2.2.2
    have bad : (55 : UInt8) = 57 :=
      Option.some.inj ((of_decide_eq_true a).symm.trans (of_decide_eq_true b))
    exact False.elim ((by decide : (55 : UInt8) ≠ 57) bad)
  rw [sigRef,sigNew,ite_eq_right short,ite_eq_right short]
  dsimp only
  rw [← same,law]

def decimal (b : Nat) := decide (48 ≤ b ∧ b ≤ 57)
def hexTail (b : Nat) := if 65 ≤ b ∧ b ≤ 70 then some (b-65+10) else none
def numericTail (b : Nat) := if b = 45 then some 10 else if b = 46 then some 11 else none

def packedRef (b m : Nat) :=
  if m = 251 then if decimal b then some (b-48) else hexTail b
  else if decimal b then some (b-48) else numericTail b

def packedNew (b m last hex : Nat) :=
  if 48 ≤ b ∧ b ≤ last then some (b-48)
  else if m = hex then hexTail b else if b = 45 ∨ b = 46 then some (b-35) else none

theorem packed_nibble (ok : (plan .nibble).valid) (b m : Nat) :
    packedRef b m = packedNew b m 57 251 ∧
    (decimal b → 48 ≤ b ∧ b-48 ≤ 9) ∧
    ∀ x, packedNew b m 57 251 = some x →
      x ≤ 15 ∧ optionByte (tagged (some (UInt8.ofNat x))) = some (some (UInt8.ofNat x)) ∧
      (1,x).1 = 1 ∧ (1,x).2 = x := by
  have tail : numericTail b = (if b = 45 ∨ b = 46 then some (b-35) else none) := by
    by_cases a : b = 45
    · subst b; rfl
    by_cases z : b = 46
    · subst b; rfl
    rw [numericTail,ite_eq_right a,ite_eq_right z,ite_eq_right (not_or_intro a z)]
  have pick (x y : Option Nat) (d : Bool) :
      (if d then y else x) = (fun i : Nat => if i = 2 then x else y) (if d then 3 else 2) := by
    let f := fun i : Nat => if i = 2 then x else y
    cases d
    · exact congrArg f ok.1.1
    · exact congrArg f ok.1.2
  have eq : packedRef b m = packedNew b m 57 251 := by
    rw [packedRef,tail,packedNew]
    by_cases mode : m = 251
    · rw [ite_eq_left mode,ite_eq_left mode,pick]
      by_cases d : 48 ≤ b ∧ b ≤ 57 <;> simp [decimal,d]
    rw [ite_eq_right mode,ite_eq_right mode,pick]
    by_cases d : 48 ≤ b ∧ b ≤ 57 <;> simp [decimal,d]
  refine ⟨eq,fun d => ?_,fun x someX => ?_⟩
  · have range := of_decide_eq_true d
    exact ⟨range.1,Nat.sub_le_sub_right range.2 48⟩
  let f := fun i : Nat => if i = 1 then 1 else x
  refine ⟨?_,option_exact _,congrArg f ok.2.1,congrArg f ok.2.2⟩
  rw [← eq,packedRef,hexTail,numericTail] at someX
  split at someX <;> split at someX
  · next d => cases someX; exact Nat.le_trans (Nat.sub_le_sub_right (of_decide_eq_true d).2 48) (by decide)
  · split at someX
    next range => cases someX; exact Nat.add_le_add_right (Nat.sub_le_sub_right range.2 65) 10
    contradiction
  · next d => cases someX; exact Nat.le_trans (Nat.sub_le_sub_right (of_decide_eq_true d).2 48) (by decide)
  split at someX
  · cases someX; decide
  split at someX
  · cases someX; decide
  contradiction

-- A Check is opaque to this operation, including the vector's elements.
structure Report where
  domain : String
  resolver : String
  ok : Bool
  problems : Nat
  warnings : Nat
  errors : Nat
  spf : Bytes
  dmarc : Bytes
  dkim : List Bytes

def Report.atCount (r : Report) : Nat → Option Nat
  | 3 => some r.problems
  | 4 => some r.warnings
  | 5 => some r.errors
  | _ => none

def nonzero (n : Nat) := decide (n ≠ 0)
def exitRef (p w e : Nat) (s : Bool) :=
  if nonzero e then 2 else if nonzero p || (s && nonzero w) then 1 else 0

def exitNew (p w e : Nat) (s : Bool) :=
  if nonzero e then 2 else if nonzero (bor 64 p (if s then w else 0)) then 1 else 0

theorem exit_code (ok : (plan .report).valid) (r : Report) (strict : Bool)
    (hp : r.problems < 2^64) (hw : r.warnings < 2^64) :
    (r.atCount 3,r.atCount 4).1 = some r.problems ∧
    (r.atCount 4,r.atCount 5).1 = some r.warnings ∧
    (r.atCount 5,r.atCount 6).1 = some r.errors ∧
    exitRef r.problems r.warnings r.errors strict =
      exitNew r.problems r.warnings r.errors strict := by
  let f := fun i => r.atCount (i+1)
  refine ⟨projection (i := 2) ok.1.1 f,projection (i := 3) ok.1.2 f,projection (i := 4) ok.2.1 f,?_⟩
  let v := if strict then r.warnings else 0
  have fit : v < 2^64 := by unfold v; split; exact hw; decide
  have active : nonzero v = (strict && nonzero r.warnings) := by
    have law := select (corner (f := strictWarning) ok.2.2 strict (nonzero r.warnings))
    unfold v
    cases strict <;> exact law
  have merged : nonzero (bor 64 r.problems v) = (nonzero r.problems || nonzero v) := by
    rw [Bool.eq_iff_iff,Bool.or_eq_true,nonzero,nonzero,nonzero,decide_eq_true_eq,
        decide_eq_true_eq,decide_eq_true_eq,Ne,or_zero hp fit]
    constructor
    · intro h
      by_cases off : r.problems = 0
      · exact .inr (fun e => h ⟨off,e⟩)
      exact .inl off
    exact fun h a => h.elim (fun f => f a.1) (fun f => f a.2)
  rw [exitRef,exitNew,merged,active]

def sep (x : UInt8) := decide (x = 32 ∨ x = 45)
def cutoff (x : UInt8) := if decide (45 < x.toNat) then false else sep x

theorem separator (ok : (plan .pattern).valid) (x : UInt8) : cutoff x = sep x := by
  unfold cutoff
  apply select
  cases a : decide (45 < x.toNat) <;> cases b : sep x
  · exact ok.1
  · exact ok.2.1
  · exact ok.2.2
  have gt := of_decide_eq_true a
  rcases of_decide_eq_true b with rfl|rfl <;> contradiction

def skip (test : UInt8 → Bool) : Bytes → Bytes
  | [] => []
  | x::xs => if test x then skip test xs else x::xs

theorem stopped (xs : Bytes) :
    skip sep (skip sep xs) = skip sep xs ∧ (skip sep xs).length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,.refl⟩
  | cons x xs ih =>
    rw [skip]
    split
    · exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
    next no => exact ⟨by rw [skip,ite_eq_right no],.refl⟩

-- The return value before restoring the absolute cursor is the entire
-- remaining suffix. A literal clears the fact established by a space.
def scanBytes (fast : Bool) : Bytes → Bytes → Bool → Option Bytes
  | [],xs,_ => some xs
  | c::cs,xs,clean =>
    if c = 32 then
      let tail := if fast then (if clean then xs else skip cutoff xs) else skip sep xs
      scanBytes fast cs tail true
    else match xs with
      | [] => none
      | x::rest => if x = c then scanBytes fast cs rest false else none

theorem coalesce (ok : (plan .pattern).valid) (pat xs : Bytes) (clean : Bool)
    (inv : clean → skip sep xs = xs) :
    scanBytes true pat xs clean = scanBytes false pat xs clean ∧
      ∀ ys, scanBytes false pat xs clean = some ys → ys.length ≤ xs.length := by
  induction pat generalizing xs clean with
  | nil => exact ⟨rfl,fun _ e => by cases e; exact .refl⟩
  | cons c cs ih =>
    rw [scanBytes.eq_def true (c::cs),scanBytes.eq_def false (c::cs)]
    dsimp only
    split
    · have eq : (if clean then xs else skip cutoff xs) = skip sep xs := by
        rw [show cutoff = sep from funext (separator ok)]
        split
        next yes => exact (inv yes).symm
        rfl
      rw [eq]
      have recStep := ih (skip sep xs) true (fun _ => (stopped xs).1)
      exact ⟨recStep.1,fun ys e => Nat.le_trans (recStep.2 ys e) (stopped xs).2⟩
    cases xs with
    | nil => exact ⟨rfl,fun _ e => nomatch e⟩
    | cons x xs =>
      dsimp only
      split
      · have rest := ih xs false (fun e => nomatch e)
        exact ⟨rest.1,fun ys e => Nat.le_succ_of_le (rest.2 ys e)⟩
      exact ⟨rfl,fun _ e => nomatch e⟩

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def matchEnd (fast : Bool) (low : String) (i : Nat) (hear : String) : Option Nat :=
  let xs := (bytes low).drop i
  (scanBytes fast (bytes hear) xs false).map fun rest => i + (xs.length - rest.length)

theorem match_end (ok : (plan .pattern).valid) (low hear : String) {i : Nat}
    (start : i < 2^64) (len : (bytes low).length < 2^64) :
    matchEnd true low i hear = matchEnd false low i hear ∧
      ∀ j, matchEnd true low i hear = some j → i ≤ j ∧ j < 2^64 := by
  unfold matchEnd
  dsimp only
  rw [(coalesce ok (bytes hear) ((bytes low).drop i) false (fun e => nomatch e)).1]
  refine ⟨rfl,fun j out => ?_⟩
  obtain ⟨ys,_,rfl⟩ := Option.map_eq_some_iff.mp out
  refine ⟨Nat.le_add_right ..,?_⟩
  rw [List.length_drop]
  by_cases inBounds : i ≤ (bytes low).length
  · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le ..) i)
      (Nat.le_of_eq (Nat.add_sub_of_le inBounds))) len
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge inBounds),Nat.zero_sub,Nat.add_zero]
  exact start

theorem endian (ok : (pair 2).valid) {o : Object} {v : View} {i : Nat}
    (live : ready o v) (span : window v.len i 2) :
    ∃ a b, read o v i = some a ∧ read o v (i+1) = some b ∧
      loadPair o v i .little = some (a.toNat + 256*b.toNat) ∧
      loadPair o v i .big = some (b.toNat + 256*a.toNat) ∧
      (a,b).1 = a ∧ (a,b).2 = b := by
  obtain ⟨a,b,l,r,law⟩ := load_pair live span
  let f := fun i : Nat => if i = 2 then a else b
  exact ⟨a,b,l,r,law .little,law .big,congrArg f ok.1,congrArg f ok.2⟩

def admission (s : Schema) (name ref impl : String) (w l r : Bytes) :=
  Boundary.bind s (bytes name) (bytes ref) (bytes impl) w {exit:=.normal l} {exit:=.normal r}

def flagByte (b : Bool) : Bytes := [UInt8.ofNat b.toNat]
def index : Option Nat → Bytes
  | none => [0]
  | some i => 1::Cert.le 8 i

def subject : Slice → Option Subject
  | .gif =>
    let get := read ⟨8,3,5,true,[]⟩ ⟨8,3,5,0,0,1⟩
    admission ⟨[.bytes],.bool,false⟩ "is_gif"
      "len>=6;0:71,1:73,2:70,3:56,(4:55|4:57),5:97"
      "len>=6;b=4;0:71,1:73,2:70,3:56,(b:55|b:57),5:97"
      (bytes "live(8,3,5);view(0,0,1);[]") (flagByte (sigRef 0 get)) (flagByte (sigNew 0 get 57))
  | .nibble =>
    admission ⟨[.u8,.u8],.optionByte,false⟩ "packed_nibble"
      "mode=251?(48..57:-48;65..70:-65+10):(48..57:-48;45:10;46:11);none"
      "48..57:-48;mode=251?(65..70:-65+10):(45..46:-35);none" [0,0]
      (tagged ((packedRef 0 0).map UInt8.ofNat)) (tagged ((packedNew 0 0 57 251).map UInt8.ofNat))
  | .report =>
    admission ⟨[.report,.bool],.u8,false⟩ "exit_code"
      "checks.Report;5?2:3?1:(strict&&4)?1:0" "checks.Report;3,4,5;5?2:(3|(strict?4:0))?1:0"
      (bytes "sample.org,resolver,false,0,0,0,Check[1],Check[0],Checks[1;0];false")
      [UInt8.ofNat (exitRef 0 0 0 false)] [UInt8.ofNat (exitNew 0 0 0 false)]
  | .pattern =>
    admission ⟨[.str,.u64,.str],.optionWord,false⟩ "match_end"
      "space:skip(32|45);literal:equal;advance" "space:once(x<=45&&(32|45));literal:window,equal;reset"
      (bytes "str(0),0,str(0)") (index (matchEnd false "" 0 "")) (index (matchEnd true "" 0 ""))
  | .ascii =>
    admission ⟨[.u8,.u8],.bool,false⟩ "eq_ignore_ascii_case"
      "lower(65..90:+32,x)=lower(65..90:+32,y)" "x=y||((x^y)=32&&97<=(x|32)<=122)"
      [65,97] (flagByte (decide (lower 65 = lower 97)))
      (flagByte (decide (65 = 97 ∨ letter 65 ∧ bxor 8 65 97 = 32)))
  | .flag =>
    admission ⟨[.u64],.u64,false⟩ "JXT_FLAG_SPLINES" "(flags&16)/16" "ShrWrap(u64,flags,4:u64)&1"
      (Cert.le 8 16) (Cert.le 8 (masked 16 / 16)) (Cert.le 8 (shift false 64 16 4 % 2))
  | k@.le | k@.be => do
    let little := match k with | .le => true | _ => false
    let value ← loadPair ⟨8,3,5,true,[1,2]⟩ ⟨8,3,5,0,2,1⟩ 0 (if little then .little else .big)
    admission ⟨[.bytes,.u64],.u16,false⟩ (if little then "LoadLe" else "LoadBe")
      (if little then "a+256*b" else "b+256*a")
      (if little then "window(i,2);le(0,1)" else "window(i,2);be(0,1)")
      (bytes "live(8,3,5);view(0,2,1);[1,2];0") (if little then [1,2] else [2,1]) (Cert.le 2 value)

def inspect (k : Slice) (compact : Bool) (budget : Nat) (raw : Bytes) := do
  let s ← subject k
  replay budget s (goal k compact) raw

-- This statement is independent of the chosen producer and of which
-- of the two residual representations is used.
def Correct : Slice → Prop
  | .gif => ∀ o v, ready o v → sigRef v.len (read o v) = sigNew v.len (read o v) 57
  | .nibble => ∀ b m, packedRef b m = packedNew b m 57 251
  | .report => ∀ r : Report, ∀ s, r.problems < 2^64 → r.warnings < 2^64 →
      exitRef r.problems r.warnings r.errors s = exitNew r.problems r.warnings r.errors s
  | .pattern => ∀ low hear i, i < 2^64 → (bytes low).length < 2^64 →
      matchEnd true low i hear = matchEnd false low i hear
  | .ascii => ∀ x y, x < 256 → y < 256 → (lower x = lower y ↔ folded x y)
  | .flag => ∀ x, shift false 64 x 4 % 2 = masked x / 16 ∧ bnot 64 x = bits 64 (fun i => !digit x i)
  | .le | .be => ∀ o v i, ready o v → window v.len i 2 →
      ∃ a b, read o v i = some a ∧ read o v (i+1) = some b ∧
      loadPair o v i .little = some (a.toNat + 256*b.toNat) ∧
      loadPair o v i .big = some (b.toNat + 256*a.toNat)

theorem sound {k : Slice} {compact : Bool} {budget : Nat} {raw : Bytes} {e : GraphCheck.Evidence}
    (run : inspect k compact budget raw = some e) : Correct k ∧ e.residual = [] := by
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨valid,closed,_⟩ := replay_sound accepted
  have h : (plan k).valid := by
    cases compact
    · exact valid
    exact (flatten _).mp valid
  refine ⟨?_,closed⟩
  cases k with
  | gif => exact fun _ _ live => (is_gif h live).1
  | nibble => exact fun b m => (packed_nibble h b m).1
  | report => exact fun r s hp hw => (exit_code h r s hp hw).2.2.2
  | pattern => exact fun x p _ start len => (match_end h x p start len).1
  | ascii => exact fun _ _ a b => ascii h a b
  | flag => exact fun x => ⟨(flag x).1,(bitwise h 64 x 0 4 false).2.1⟩
  | le | be =>
    intro o v i live span
    obtain ⟨a,b,l,r,x,y,_⟩ := endian h live span
    exact ⟨a,b,l,r,x,y⟩

end OathKernel.Structured
