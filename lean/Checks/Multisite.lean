import Oath.BIR.Generic.Enum
import Oath.BIR.Generic.Project
import Checks.Translator
import Checks.Support

/- Run the packet machine itself on fixed v33 controls. This observer
   follows only deterministic ticks; stopping early, hitting an open
   request or exhausting the prefix cannot manufacture a visit. -/
namespace Checks.Multisite
open Oath.BIR.Generic Oath.BIR.Generic.Batch
set_option backward.match.sparseCases false

def remainder : Request :=
  ⟨⟨0,1,4⟩,0,.arithmetic 5 ⟨64,true⟩ .rem 3 4,some 8,[⟨438,439,.arithmetic⟩]⟩

def bytes2 : Shape := ⟨8,.owned 2⟩

def store : Request := ⟨⟨0,1,7⟩,0,.store 1 6 7 bytes2,some 4,[⟨473,474,.bounds⟩]⟩

def load : Request :=
  ⟨⟨0,1,13⟩,0,.load 13 1 12 bytes2,some 13,[⟨540,541,.ownership⟩,⟨550,551,.bounds⟩]⟩

def batch := [remainder,store,load]

def edit (src : List Nat) := (((src.set 438 31).set 473 1).set 540 1).set 550 1

-- Change a symbol byte in the trailing name table. The operational image
-- ignores names, so decoded-image equality alone cannot reject this edit.
def hidden (dst : List Nat) := dst.set (dst.length-3) 120

def wrongSite := [remainder,store,{load with site := ⟨0,1,12⟩}]
def wrongRole := [remainder,store,{load with fields := [⟨540,541,.bounds⟩,⟨550,551,.ownership⟩]}]
def wrongEnd := [remainder,store,{load with fields := [⟨540,542,.ownership⟩,⟨550,551,.bounds⟩]}]

def input (x : Nat) : Config :=
  (.run ⟨0,⟨0,0,fun | .slot 0 => some (.word x) | _ => none⟩,[]⟩,{memory := .empty})

def tick (p : Code) : Config → Option Config
  | (.stop ..,_) => none
  | (.run s,w) =>
    match (dispatch p (.run s,w) : Packets.Op (.run s)) with
    | .tick j m => some (j,{w with memory := m})
    | _ => none

theorem tick_step (h : tick p i = some j) : Step (dispatch p) i j := by
  obtain ⟨ctl,w⟩ := i
  cases ctl with
  | stop => contradiction
  | run s =>
    rw [tick] at h
    unfold Step
    generalize dispatch p (.run s,w) = pkt at *
    change Packets.Op (.run s) at pkt
    cases pkt with
    | tick t m => cases h; exact ⟨(),rfl⟩
    | request | interrupt | assign => contradiction

def walk (p : Code) (entry : Config) : Nat → Option Config
  | 0 => some entry
  | n+1 => (walk p entry n).bind (tick p)

theorem walk_reachable (h : walk p entry n = some i) : Reachable p entry i := by
  induction n generalizing i with
  | zero => cases h; exact .start
  | succ n ih =>
    obtain ⟨prev,first,last⟩ := Option.bind_eq_some_iff.mp h
    exact .step (ih first) (tick_step last)

def passes (c : Check) (s : State) (w : World) : Bool :=
  match c.eval s w.memory with
  | some (.ok _) => true
  | _ => false

theorem passes_iff : passes c s w = true ↔ Precondition c s w.memory := by
  unfold passes Precondition
  cases c.eval s w.memory with
  | none => simp
  | some r => cases r <;> simp

def observe (p : Code) (entry : Config) (n : Nat) (r : Request) : Option (Site × Bool) := do
  let (.run s,w) ← walk p entry n | none
  return (point s,passes r.check s w)

def Visited (p : Code) (entry : Config) (r : Request) (valid : Bool) :=
  ∃ s w, ReachableAt p entry r.site s w ∧ (Precondition r.check s w.memory ↔ valid = true)

theorem visit (h : observe p entry n r = some (r.site,valid)) : Visited p entry r valid := by
  obtain ⟨⟨ctl,w⟩,run,e⟩ := Option.bind_eq_some_iff.mp h
  cases ctl with
  | stop => contradiction
  | run s =>
    have eq : (point s,passes r.check s w) = (r.site,valid) := Option.some.inj e
    exact ⟨s,w,⟨walk_reachable run,(Prod.mk.inj eq).1⟩,by rw [← (Prod.mk.inj eq).2,passes_iff]⟩

theorem refused (bad : Visited p entry r false) (mem : r ∈ rs) : ¬ Authorized p rs entry := by
  obtain ⟨s,w,v,fails⟩ := bad
  intro ok
  exact Bool.false_ne_true (fails.mp (ok r mem s w v))

def isGap (p : Code) (entry : Config) (n : Nat) : Option (Bool × Oath.BIR.Origin) := do
  let (.stop _ e,_) ← walk p entry n | none
  match e with
  | .trap 3 o none => return (false,o)
  | .proofGap o => return (true,o)
  | _ => none

theorem exit_reached (h : isGap p entry n = some (gap,o)) :
    ∃ s w, Reachable p entry (.stop s (if gap then .proofGap o else .trap 3 o),w) := by
  obtain ⟨⟨ctl,w⟩,run,e⟩ := Option.bind_eq_some_iff.mp h
  cases ctl with
  | run => contradiction
  | stop s reason =>
    cases reason with
    | trap k orig caller =>
      have key : k = 3 := by
        by_cases hit : k = 3
        · exact hit
        · simp [hit] at e
      subst k
      cases caller <;> try contradiction
      cases e
      exact ⟨s,w,walk_reachable run⟩
    | proofGap orig =>
      cases e
      exact ⟨s,w,walk_reachable run⟩
    | _ => contradiction

def loopStore : Request := ⟨⟨0,7,3⟩,0,.store 1 12 13 bytes2,some 20,[⟨883,884,.bounds⟩]⟩

def context : World := {memory := .empty}

-- Two successful integer guards compute an out-of-bounds index. The
-- competing runs have the same prefixes up to and including that visit.
def plus : Request := ⟨⟨0,0,0⟩,0,.arithmetic 2 ⟨64,false⟩ .add 0 1,none,[]⟩
def times : Request := ⟨⟨0,0,1⟩,0,.arithmetic 3 ⟨64,false⟩ .mul 2 2,none,[]⟩
def access : Request := ⟨⟨0,0,2⟩,0,.load 4 1 3 bytes2,some 9,[]⟩
def requests := [plus,times,access]
def guards : Code := requests.map fun r => (r.site,{action := .guard r.check .checked,origin := r.origin})
def guardState : State :=
  ⟨0,⟨0,0,fun
    | .reg 0 | .reg 1 => some (.word 1)
    | .slot 0 => some (.buffer (.word 8) 2 (fun _ => .word 42))
    | .slot 1 => some (.owned 8 2 (fun _ => 42))
    | _ => none⟩,[]⟩

def initial : Config := (.run guardState,context)

theorem unsafe_among_safe :
    Visited guards initial plus true ∧ Visited guards initial times true ∧
    Visited guards initial access false ∧ ¬ Authorized guards requests initial := by
  have bad : Visited guards initial access false := visit (n := 2) rfl
  exact ⟨visit (n := 0) rfl,visit (n := 1) rfl,bad,refused bad (.tail _ (.tail _ (.head _)))⟩

def guardSteps := 3

theorem proof_gap :
    (∃ s w, Reachable guards initial (.stop s (.trap 3 (some 9)),w)) ∧
    (∃ s w, Reachable (rewrite guards (sites requests)) initial (.stop s (.proofGap (some 9)),w)) ∧
    ¬ Equivalent guards (rewrite guards (sites requests)) initial := by
  refine ⟨exit_reached (gap := false) (n := guardSteps) (o := some 9) rfl,
    exit_reached (gap := true) (n := guardSteps) (o := some 9) rfl,?_⟩
  intro eq
  let s := write (write guardState 2 2) 3 4
  have atLoad : Reachable guards initial (.run s,context) := walk_reachable (n := 2) rfl
  have impossible := eq.packets _ atLoad
  change finish s context.memory (.proofGap (some 9)) =
    finish s context.memory (.trap 3 (some 9)) at impossible
  cases impossible

-- A volatile u64 result is the index of the following load. The reply
-- need only change that register. Both the good and bad replies are legal.
def volatileRow := [0,0,125,0,2,3,0,0]
def indexRow := [1,2,1,0,0,1,2,0,0,0,0,34,1,0,1,2,0,0,0,0,0]
def mixedBytes := volatileRow ++ indexRow ++ [0,0]
def mixedLayout : V31.Layout :=
  {types := [.number ⟨8,false⟩,.number ⟨64,false⟩,.array 0 2],slots := [2],regs := [1,0,1],
    frame := 0,stop := mixedBytes.length}
def mixed : Code :=
  let read := do
    let rows ← Oath.BIR.Wire.many 2 (V31.instruction mixedLayout mixedLayout.locals)
    return rows.map V31.Row.instruction ++ [(← V31.endBlock mixedLayout 1).2]
  match read.run mixedBytes with
  | some (rows,[]) => rows.zipIdx.map fun (op,j) => (⟨0,0,j⟩,op)
  | _ => []

def indexRequest : Request :=
  ⟨⟨0,0,1⟩,0,.load 1 0 0 bytes2,none,[⟨17,18,.ownership⟩,⟨26,27,.bounds⟩]⟩

def mixedValues (index : Option Nat) : Values
  | .slot 0 => some (.owned 8 2 (fun _ => 42))
  | .reg 0 => index.map Datum.word
  | .reg 2 => some (.word 8)
  | _ => none

def before : State := ⟨0,⟨0,0,mixedValues none⟩,[]⟩
def mixedEntry : Config := (.run before,context)
def reply (n : Nat) : Reply := ⟨.resume (mixedValues (some n)),context.memory.heap,[n],[]⟩

theorem opaque_reply (n : Nat) :
    Visited mixed mixedEntry indexRequest (decide (n < 2)) := by
  have seen : Reachable mixed mixedEntry
      ((reply n).transfer.next before,
        ⟨(reply n).update context.memory,[.interaction (point before) (volatileRow.take 6) [n]],context.mode⟩) :=
    .step .start (request_step (payload := volatileRow.take 6) (s := before) (w := context)
      rfl (reply n))
  refine ⟨_,_,⟨seen,rfl⟩,?_⟩
  change Precondition (.load 1 0 0 bytes2) ⟨0,⟨0,1,mixedValues (some n)⟩,[]⟩ context.memory ↔ _
  by_cases small : n < 2
  · have raw := Nat.lt_trans small (by decide : 2 < 2^64)
    simp [Precondition,Check.eval,view,bytes2,operand,word,mixedValues,readAt,guard,small,raw]
  · by_cases raw : n < 2^64
    · simp [Precondition,Check.eval,view,bytes2,operand,word,mixedValues,readAt,guard,small,raw]
    · have invalid : operand ⟨0,⟨0,1,mixedValues (some n)⟩,[]⟩ 64 0 = none := by
        simp [operand,word,mixedValues,guard,raw]
      simp [Precondition,Check.eval,invalid,view,bytes2,mixedValues,guard,small]

theorem opaque_index :
    (fetch mixed indexRequest.site).any (fun i =>
      decide (i.action = .guard indexRequest.check .checked ∧ i.fields = indexRequest.fields)) = true ∧
    Visited mixed mixedEntry indexRequest true ∧
    ¬ Authorized mixed [indexRequest] mixedEntry :=
  ⟨by decide +kernel,opaque_reply 1,refused (opaque_reply 2) (.head _)⟩

def interaction (n : Nat) := Event.interaction (point before) (volatileRow.take 6) [n]
def after (n : Nat) : State := ⟨0,⟨0,1,mixedValues (some n)⟩,[]⟩
def first : World := {memory := .empty,history := [interaction 1]}
def later : World := {memory := .empty,history := [interaction 2,interaction 1]}
def mixedSteps := 4

theorem late_visit :
    ReachableAt mixed mixedEntry indexRequest.site (after 1) first ∧
    Precondition indexRequest.check (after 1) first.memory ∧
    ReachableAt mixed mixedEntry indexRequest.site (after 2) later ∧
    ¬ Precondition indexRequest.check (after 2) later.memory := by
  have one : Reachable mixed mixedEntry (.run (after 1),first) :=
    .step .start ⟨reply 1,rfl⟩
  have two : Reachable mixed mixedEntry (.run (write (after 1) 1 42),first) :=
    .step one ⟨(),rfl⟩
  have back : Reachable mixed mixedEntry (.run ((write (after 1) 1 42).goto 0),first) :=
    .step two ⟨(),rfl⟩
  have four : Reachable mixed mixedEntry (.run (after 2),later) :=
    .step back ⟨reply 2,rfl⟩
  refine ⟨⟨one,rfl⟩,⟨_,rfl⟩,⟨four,rfl⟩,?_⟩
  intro ok
  exact Bool.false_ne_true ((passes_iff (w := later)).mpr ok)

-- A single legal reply reaches the same failing load in both programs.
-- Inspect the history and both stopping packets, including the origin.
theorem open_gap :
    let edited := rewrite mixed [indexRequest.site]
    let w : World := {memory := .empty,history := [interaction 2]}
    WideReachable mixed mixedEntry (.stop (after 2) (.trap 3 none),w) ∧
    WideReachable edited mixedEntry (.stop (after 2) (.proofGap none),w) ∧
    ¬ EquivalentWide mixed edited mixedEntry := by
  intro edited w
  have old : WideReachable mixed mixedEntry (.run (after 2),w) :=
    .step .start (.canonical ⟨reply 2,rfl⟩)
  have new : WideReachable edited mixedEntry (.run (after 2),w) :=
    .step .start (.canonical ⟨reply 2,rfl⟩)
  refine ⟨old.step (.canonical ⟨(),rfl⟩),new.step (.canonical ⟨(),rfl⟩),?_⟩
  intro eq
  have bad := eq.packets _ old
  change finish (after 2) w.memory (.proofGap none) = finish (after 2) w.memory (.trap 3 none) at bad
  cases bad

-- Two independent instruction substitutions can preserve every projected
-- prefix separately. The second exposes the cell written by the first.
def hiddenRun (storeBit expose : Bool) : Code :=
  [(⟨0,0,0⟩,{action := .literal 0 storeBit.toNat}),
   (⟨0,0,1⟩,{action := if expose then .copy (.reg 1) (.reg 0) false else .literal 1 0}),
   (⟨0,0,2⟩,{action := .ret 1})]

def visible (storeBit expose : Bool) (n : Nat) : Option Nat := do
  let (.stop _ (.returned (.word v)),_) ← walk (hiddenRun storeBit expose) initial n | none
  return v

theorem hidden_cell :
    (∀ n, visible true false n = visible false false n) ∧
    (∀ n, visible false true n = visible false false n) ∧
    visible true true 3 ≠ visible false false 3 := by
  have ended (a b : Bool) (n) : walk (hiddenRun a b) initial (4+n) = none := by
    induction n with
    | zero => cases a <;> cases b <;> rfl
    | succ n ih => rw [Nat.add_succ,walk,ih]; rfl
  refine ⟨?_,?_,by decide +kernel⟩ <;> intro n <;>
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | k+4 => simp only [visible,Nat.add_comm k 4,ended,Option.bind_eq_bind,Option.bind_none]

-- A Vec projects its buffer through field zero. Include the last
-- take/taken byte and both source offsets in each instruction.
def vecTypes : List V31.Kind :=
  [.number ⟨8,false⟩,.number ⟨64,false⟩,.buffer 0,.record 7,.boolean,.float 32]

def vecLayout : V31.Layout :=
  {types := vecTypes,slots := [3],regs := [2,1,0,1,4,5],records := [(7,[2])],frame := 0,stop := 0}

def row (bytes : List Nat) (l : V31.Layout := vecLayout) : Option (Action × List Oath.BIR.Wire.Span) := do
  let (r,[]) ← (V31.instruction {l with stop := bytes.length} {}).run bytes | none
  return (r.instruction.action,r.instruction.fields)

def vecField := [0,1,1,0,2]
def vecRead := [1,0,0,0] ++ vecField ++ [1,0,34,0] ++ vecField ++ [0,0]
def vecGet := [0,1,7,54,2,0] ++ vecField ++ [1,0,0,9,3]
def vecSet := [0,1,8,55] ++ vecField ++ [1,2,0,0,10,4]
def openRow (bytes : List Nat) (l : V31.Layout := vecLayout) :=
  (row bytes l).any (fun (op,fields) => (op matches .effect _) && fields.isEmpty)

theorem vec_decode :
    row vecRead = some (.bufField 0 0 (.word 8),[]) ∧
    row ([0,0,53,3,0] ++ vecField ++ [0,0]) = some (.bufLen 3 0 (.word 8),[]) ∧
    row [0,0,51,0,0,0,0] = some (.empty 0 (.word 8),[]) ∧
    row vecGet = some (.guard (.bufGet 2 0 1 8) .checked,[⟨12,13,.bounds⟩]) ∧
    row (vecGet.set 12 1) = some (.guard (.bufGet 2 0 1 8) .proved,[⟨12,13,.bounds⟩]) ∧
    row vecSet = some (.guard (.bufSet 0 1 2 8) .checked,[⟨11,12,.bounds⟩]) ∧
    row (vecSet.set 11 1) = some (.guard (.bufSet 0 1 2 8) .proved,[⟨11,12,.bounds⟩]) := by
  decide +kernel

theorem vec_refusal :
    openRow (vecGet.set 13 1) ∧ openRow (vecSet.set 12 1) ∧
    openRow (vecGet.set 9 1) ∧ openRow (vecGet.set 10 0) ∧
    openRow (vecGet.set 11 2) ∧ openRow (vecSet.set 10 1) ∧
    openRow (vecRead.set 7 1) ∧ row (vecGet.set 12 3) = none ∧
    openRow ([0,0,58] ++ vecField ++ [1,0,0]) := by decide +kernel

def borrowLayout : V31.Layout :=
  {vecLayout with types := vecTypes.set 0 .text, records := [(7,[2])]}
def rowsLayout : V31.Layout :=
  {borrowLayout with types := vecTypes.set 0 (.record 8), records := [(7,[2]),(8,[1,4,5])]}
def borrowPlace := [0,2,1,0,2,2,1,0,1]
def borrowRow := [1,0,2,0] ++ borrowPlace ++ [3,0,34,2] ++ borrowPlace ++ [0,0]
def rowType := BorrowType.record 0 8 [.word 64,.word 1,.word 32]
def namedType := BorrowType.record 1 1 [.text,.word 64]

theorem borrow_decode :
    row borrowRow borrowLayout = some (.borrow 2 0 1 (.text 0),[]) ∧
    row borrowRow rowsLayout = some (.borrow 2 0 1 rowType,[]) ∧
    V31.supported [] {action := .borrow 2 0 1 (.text 0)} = false ∧
    promote {action := .borrow 2 0 1 (.text 0)} = {action := .borrow 2 0 1 (.text 0)} ∧
    (let data := fun i => Datum.record 8 [.word i,.word 1,.word 6]
     let s := guardState.write (.slot 0) (.buffer (.object rowType) 2 data)
     execute [] context.mode s context.memory {action := .borrow 2 0 1 rowType} =
       .tick (.run (s.write (.reg 2) (data 1))) context.memory) ∧
    execute [] context.mode guardState context.memory {action := .borrow 2 0 3 (.text 0)} =
      finish guardState context.memory .unsupported ∧
    (let s := guardState.write (.slot 0) (.buffer (.object (.text 0)) 1 (fun _ => .text []))
     execute [] context.mode s context.memory {action := .borrow 2 0 1 (.text 0),origin := some 9} =
       finish s context.memory (.proofGap (some 9))) := by
  exact ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl⟩

theorem borrow_refusal :
    openRow (borrowRow.set 2 3) borrowLayout ∧ openRow (borrowRow.set 4 1) borrowLayout ∧
    openRow (borrowRow.set 7 1) borrowLayout ∧ openRow (borrowRow.set 21 3) borrowLayout ∧
    openRow (borrowRow.set 10 3) borrowLayout ∧ openRow (borrowRow.set 24 1) borrowLayout ∧
    openRow (borrowRow.set 12 0) borrowLayout ∧ openRow (borrowRow.set 25 0) borrowLayout ∧
    openRow ((borrowRow.set 12 0).set 25 0) borrowLayout ∧
    openRow ([1,2,2,0] ++ borrowPlace ++ [0,34,2] ++ borrowPlace ++ [0,0]) borrowLayout ∧
    openRow borrowRow {borrowLayout with regs := [2,4,0]} ∧
    openRow borrowRow {borrowLayout with regs := [2,1,1]} ∧
    openRow borrowRow {borrowLayout with types := borrowLayout.types.set 2 (.buffer 1)} ∧
    openRow borrowRow {borrowLayout with records := [(7,[2,2])]} ∧
    openRow borrowRow {rowsLayout with records := [(7,[2])]} ∧
    openRow borrowRow {rowsLayout with records := [(7,[2]),(8,[2])]} := by
  repeat' apply And.intro
  all_goals decide +kernel

-- Ranges and UTF-8 validation are reported separately by the CLI.
-- These operations still issue requests and have no editable fields.
theorem window_refusal :
    openRow [0,0,50,3,1,0,1,2,0,0,0] ∧
    openRow [0,0,50,3,1,0,1,2,1,0,0] ∧
    openRow ([0,0,62,3,0] ++ vecField ++ [1,3,0,0,0,0]) ∧
    openRow ([0,0,62,3,0] ++ vecField ++ [1,3,1,0,0,0]) ∧
    openRow ([0,0,63,3] ++ vecField ++ [1,3,0,0,0]) ∧
    openRow ([0,0,63,3] ++ vecField ++ [1,3,1,0,0]) := by decide +kernel

def recordLayout : V31.Layout :=
  {vecLayout with types := vecTypes ++ [.record 8], slots := [6], records := [(8,[1,3,3]),(7,[2])]}
def nestedField := [0,2,1,1,3,1,0,2]
def nestedLen := [0,0,53,3,0] ++ nestedField ++ [0,0]

theorem record_decode :
    row nestedLen recordLayout = some (.pureOpaque 3 64,[]) ∧
    row ((nestedLen.set 8 2).set 3 1) recordLayout = some (.pureOpaque 1 64,[]) ∧
    openRow nestedLen vecLayout ∧ openRow nestedLen {recordLayout with records := [(8,[1,3,3])]} ∧
    openRow (nestedLen.set 8 0) recordLayout ∧ openRow (nestedLen.set 11 1) recordLayout ∧
    openRow (nestedLen.set 9 2) recordLayout ∧ openRow (nestedLen.set 12 0) recordLayout ∧
    openRow (nestedLen.set 3 2) recordLayout ∧
    openRow ([0,0,54,2,0] ++ nestedField ++ [1,0,0,0,0]) recordLayout ∧
    openRow ([0,0,55] ++ nestedField ++ [1,2,0,0,0,0]) recordLayout := by
  repeat' apply And.intro
  all_goals decide +kernel

def changed : Code :=
  [(⟨0,0,0⟩,{action := .bufLen 3 0 (.word 8)}), (⟨0,0,1⟩,{action := .pureStore 0}),
   (⟨0,0,2⟩,{action := .guard (.bufGet 2 0 1 8) .checked})]

-- A legal reply to a field write can replace the whole buffer. The
-- saved length stays two even though index one is now out of bounds.
theorem stale_buffer :
    let s := write guardState 3 2
    let t := s.write (.slot 0) (.buffer (.word 8) 0 (fun _ => .word 0))
    ReachableAt changed initial ⟨0,0,2⟩ t context ∧ word t 3 = some 2 ∧
    ¬ Precondition (.bufGet 2 0 1 8) t context.memory := by
  intro s t
  have seen : Reachable changed initial (.run s,context) := .step .start ⟨(),rfl⟩
  have next : Reachable changed initial (.run t,context) :=
    .step seen (pure_slot (i := {action := .pureStore 0}) rfl rfl context
      (.buffer (.word 8) 0 (fun _ => .word 0)))
  exact ⟨⟨next,rfl⟩,rfl,fun ok => Bool.false_ne_true ((passes_iff (w := context)).mpr ok)⟩

def constRow (v : V31.ConstNode) : V31.Constant :=
  let pool : V31.Pool := ⟨vecTypes,[],[true],[v]⟩
  ⟨9,0,pool.compile 0 0⟩
def bakedRow (v : V31.ConstNode) := row [0,0,1,2,9,0,0] {vecLayout with consts := [constRow v]}

theorem data_decode :
    bakedRow (.scalar (.number ⟨8,false⟩) 255) = some (.baked 2 ⟨0,[(0,.word 255)]⟩,[]) ∧
    (bakedRow (.scalar (.number ⟨8,false⟩) 256)).any (fun p => p.1 matches .effect _) ∧
    (bakedRow (.scalar (.number ⟨8,true⟩) 1)).any (fun p => p.1 matches .effect _) ∧
    (bakedRow .fnSummary).any (fun p => p.1 matches .effect _) ∧
    row ([0,0,35] ++ vecField ++ [0,0,0]) = some (.pureStore 0,[]) ∧
    row [0,0,4,4,4,3,4,0,0] = some (.complement 4 1 4,[]) ∧
    row [0,0,4,2,0,4,2,0,0] = some (.complement 2 8 2,[]) ∧
    row [0,0,5,5,5,16,5,5,0,0] = some (.fp (.reg 5) (.binary .f32 16 5 5),[]) ∧
    row [0,0,5,5,5,19,5,5,0,0] = some (.fp (.reg 5) (.binary .f32 19 5 5),[]) ∧
    openRow [0,0,5,5,5,20,5,5,0,0] ∧
    plain ⟨8,false⟩ 34 3 9 = some 6 ∧ plain ⟨8,true⟩ 35 128 9 = some 192 := by
  decide +kernel

def dataLayout : V31.Layout :=
  {vecLayout with types := vecTypes ++ [.record 10,.tuple [0,0],.enumeration 11,.text],
                   records := [(7,[2]),(10,[0])], enums := [(11,⟨[[0],[0]],false,0⟩)],
                   regs := vecLayout.regs ++ [6,7,8,9]}

def castLayout : V31.Layout :=
  {vecLayout with types := [.number ⟨64,true⟩,.number ⟨64,false⟩,.float 32,.float 64,.float 16],
                  regs := [0,1,2,3,4]}

def sampleLayout (w : Nat) := {mixedLayout with types := [.float w,.number ⟨64,false⟩,.slice 0]}

theorem float_decode :
    row [0,0,6,3,2,3,7,2,0,0] castLayout = some (.fp (.reg 3) (.convert .f32 .f64 2),[]) ∧
    row [0,0,6,2,3,2,8,3,0,0] castLayout = some (.fp (.reg 2) (.convert .f64 .f32 3),[]) ∧
    row [0,0,5,3,3,19,3,3,0,0] castLayout = some (.fp (.reg 3) (.binary .f64 19 3 3),[]) ∧
    row indexRow (sampleLayout 32) = some (.guard (.load 1 0 0 ⟨32,.slice none⟩) .checked,
      [⟨9,10,.ownership⟩,⟨18,19,.bounds⟩]) ∧
    row ((indexRow.set 9 1).set 18 1) (sampleLayout 64) = some (.guard (.load 1 0 0 ⟨64,.slice none⟩) .proved,
      [⟨9,10,.ownership⟩,⟨18,19,.bounds⟩]) := by decide +kernel

theorem float_refusal :
    openRow [0,0,6,3,2,3,7,3,0,0] castLayout ∧
    openRow [0,0,6,2,3,2,7,3,0,0] castLayout ∧
    openRow [0,0,6,3,2,3,8,2,0,0] castLayout ∧
    openRow [0,0,5,3,3,19,3,2,0,0] castLayout ∧
    openRow [0,0,5,2,3,19,3,3,0,0] castLayout ∧
    openRow [0,0,5,4,4,19,4,4,0,0] castLayout ∧
    openRow [0,0,5,1,1,19,1,1,0,0] castLayout ∧
    openRow [1,3,3,0,2,0,5,3,3,19,3,3,0,0] castLayout ∧
    openRow indexRow (sampleLayout 16) ∧
    openRow indexRow {sampleLayout 32 with regs := [0,0,1]} ∧
    openRow [1,2,1,0,0,1,2,0,0,2,3,0,34,1,0,1,2,0,0,2,3,0,0] (sampleLayout 32) ∧
    openRow (indexRow.set 9 1) (sampleLayout 32) ∧
    openRow (indexRow.set 7 2) (sampleLayout 64) ∧
    row [0,0,35,0,1,2,0,0,0,1,0,0] (sampleLayout 32) = none := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem floatCast_decode :
    row [0,0,6,2,1,2,4,1,0,0] castLayout = some (.fp (.reg 2) (.fromInt .f32 ⟨64,false⟩ 1),[]) ∧
    row [0,0,6,3,0,3,3,0,0,0] castLayout = some (.fp (.reg 3) (.fromInt .f64 ⟨64,true⟩ 0),[]) ∧
    row [0,0,6,3,1,3,4,1,0,0] castLayout = some (.fp (.reg 3) (.fromInt .f64 ⟨64,false⟩ 1),[]) ∧
    row [0,0,6,2,0,2,3,0,0,0] castLayout = some (.fp (.reg 2) (.fromInt .f32 ⟨64,true⟩ 0),[]) ∧
    row [0,0,6,1,2,1,6,2,0,0] castLayout = some (.fp (.reg 1) (.toInt .f32 ⟨64,false⟩ 2),[]) ∧
    row [0,0,6,0,3,0,5,3,0,0] castLayout = some (.fp (.reg 0) (.toInt .f64 ⟨64,true⟩ 3),[]) ∧
    row [0,0,6,1,0,1,9,0,0,0] castLayout = some (.cast 1 ⟨64,true⟩ ⟨64,false⟩ 0,[]) := by
  decide +kernel

-- Wrong signedness, register declarations, ownership, narrowing to f16,
-- wrong saturation tags and width-changing bitcasts stay open.
theorem floatCast_refusal :
    openRow [0,0,6,2,1,2,3,1,0,0] castLayout ∧
    openRow [0,0,6,3,0,3,4,0,0,0] castLayout ∧
    openRow [0,0,6,2,1,2,4,0,0,0] castLayout ∧
    openRow [0,0,6,3,1,2,4,1,0,0] castLayout ∧
    openRow [1,3,2,0,1,0,6,2,1,2,4,1,0,0] castLayout ∧
    openRow [0,0,6,4,1,4,4,1,0,0] castLayout ∧
    openRow [0,0,6,1,2,1,5,2,0,0] castLayout ∧
    openRow [0,0,6,0,3,0,6,3,0,0] castLayout ∧
    openRow [0,0,6,2,1,2,9,1,0,0] castLayout := by
  decide +kernel

def bitsLayout : V31.Layout :=
  {castLayout with types := castLayout.types ++ [V31.Kind.number ⟨32,false⟩,.number ⟨16,false⟩],
                   regs := [0,1,2,3,4,5,6]}

theorem floatBits_decode :
    row [0,0,6,3,1,3,9,1,0,0] bitsLayout = some (.fp (.reg 3) (.bitcast .f64 1),[]) ∧
    row [0,0,6,1,3,1,9,3,0,0] bitsLayout = some (.fp (.reg 1) (.bitcast .f64 3),[]) ∧
    row [0,0,6,0,3,0,9,3,0,0] bitsLayout = some (.fp (.reg 0) (.bitcast .f64 3),[]) ∧
    row [0,0,6,2,5,2,9,5,0,0] bitsLayout = some (.fp (.reg 2) (.bitcast .f32 5),[]) ∧
    row [0,0,6,5,2,5,9,2,0,0] bitsLayout = some (.fp (.reg 5) (.bitcast .f32 2),[]) ∧
    row [0,0,7,2,8,0,2,0,0] bitsLayout = some (.fp (.reg 2) (.math .f32 0 2),[]) ∧
    row [0,0,7,3,9,4,3,0,0] bitsLayout = some (.fp (.reg 3) (.math .f64 4 3),[]) := by
  decide +kernel

theorem floatBits_refusal :
    openRow [0,0,6,0,2,0,9,2,0,0] bitsLayout ∧
    openRow [0,0,6,4,6,4,9,6,0,0] bitsLayout ∧
    openRow [0,0,6,1,2,1,9,2,0,0] bitsLayout ∧
    openRow [0,0,6,1,3,1,9,2,0,0] bitsLayout ∧
    openRow [0,0,6,2,3,1,9,3,0,0] bitsLayout ∧
    openRow [1,3,1,0,3,0,6,1,3,1,9,3,0,0] bitsLayout ∧
    openRow [0,0,7,4,10,0,4,0,0] bitsLayout ∧
    openRow [0,0,7,1,3,0,1,0,0] bitsLayout ∧
    openRow [0,0,7,2,8,0,3,0,0] bitsLayout ∧
    openRow [0,0,7,3,8,1,2,0,0] bitsLayout ∧
    openRow [1,3,2,0,2,0,7,2,8,0,2,0,0] bitsLayout ∧
    row [0,0,7,2,8,5,2,0,0] bitsLayout = none := by
  repeat' apply And.intro
  all_goals decide +kernel

def laneLayout := {vecLayout with types := [.float 32,.floatLanes 32 8,.boolean,.array 2 8,
                                             .float 64,.floatLanes 64 2,.array 2 2],
                                   regs := [0,1,2,3,4,5,6]}
def selectRow := [0,0,105,1,1,1,4,3,3,1,1,0,1,0,0]
def reduceRow := [0,0,105,1,0,1,10,1,1,0,1,0,0]

-- v33 includes FromBitmask and Bitcast in LaneOpKind, and CompressBits,
-- ExpandBits and Crc32cRawU64 in BirBinOp. Preserve the literal request
-- without granting any editable fields. Reject the first unused tags.
theorem subopcodes32 :
    let lane := fun kind => [0,0,105,1,1,1,kind,1,1,0,1]
    let binary := fun code op => [0,0,code,1,1,op,1,1]
    let check := fun bytes layout => row (bytes ++ [9,3]) layout = some (.effect bytes,[])
    check (lane 20) laneLayout ∧ check (lane 21) laneLayout ∧
    check (binary 5 37) vecLayout ∧ check (binary 5 38) vecLayout ∧ check (binary 5 39) vecLayout ∧
    check (binary 9 37) laneLayout ∧ check (binary 9 38) laneLayout ∧ check (binary 9 39) laneLayout ∧
    row (lane 22 ++ [9,3]) laneLayout = none ∧
    row (binary 5 40 ++ [9,3]) vecLayout = none ∧ row (binary 9 40 ++ [9,3]) laneLayout = none := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

theorem lanes_decode :
    let f := Simd.mk .f32 8
    let splat := [0,0,10,1,1,0,0,0]
    let div := [0,0,9,5,5,19,5,5,0,0]
    let gt := [0,0,9,3,1,25,1,1,0,0]
    row splat laneLayout = some (.simd (.reg 1) f (.splat 0) (splat.take 6),[]) ∧
    row div laneLayout = some (.simd (.reg 5) ⟨.f64,2⟩ (.binary 19 5 5) (div.take 8),[]) ∧
    row gt laneLayout = some (.simd (.reg 3) f (.binary 25 1 1) (gt.take 8),[]) ∧
    row selectRow laneLayout = some (.simd (.reg 1) f (.select 3 1 1) (selectRow.take 13),[]) ∧
    row reduceRow laneLayout = some (.simd (.reg 0) f (.reduceAdd 1) (reduceRow.take 11),[]) := by
  decide +kernel

theorem lanes_refusal :
    let splat := [0,0,10,1,1,0,0,0]
    openRow splat {laneLayout with types := [.float 32,.floatLanes 32 0]} ∧
    openRow splat {laneLayout with types := [.float 32,.floatLanes 32 65]} ∧
    openRow splat {laneLayout with types := [.float 16,.floatLanes 16 8]} ∧
    openRow (splat.set 5 4) laneLayout ∧
    openRow [0,0,9,1,1,0,1,1,0,0] laneLayout ∧
    openRow [0,0,9,1,1,20,1,1,0,0] laneLayout ∧
    openRow [0,0,9,1,1,16,5,1,0,0] laneLayout ∧
    openRow [0,0,9,1,1,25,1,1,0,0] laneLayout ∧
    openRow [0,0,9,6,1,25,1,1,0,0] laneLayout ∧
    openRow (selectRow.set 8 6) laneLayout ∧
    openRow (selectRow.set 9 5) laneLayout ∧
    openRow (selectRow.set 12 0) laneLayout ∧
    openRow (reduceRow.set 4 4) laneLayout ∧
    openRow (reduceRow.set 6 1) laneLayout ∧
    openRow [0,0,105,1,0,1,10,2,1,1,0,1,0,0] laneLayout ∧
    openRow [0,0,105,1,0,1,10,1,1,1,0,0,1,0,0] laneLayout ∧
    openRow [1,3,1,0,0,0,10,1,1,0,0,0] laneLayout := by
  repeat' apply And.intro
  all_goals decide +kernel

-- A borrowed field carries a second copy of the place in its ownership
-- row. Both must match the layout and the actual destination register.
def enumLayout := {dataLayout with slots := [8,8], enums := [(11,⟨[[0],[0]],false,0⟩)]}
def armBytes (k : Nat) :=
  let path := [0,1,0,k,0,0]
  [1,0,2,0] ++ path ++ [1,0,34,2] ++ path ++ [0,0]
def armRead (k : Nat) := Action.variantRead 2 11 (.slot 0) k 0 ((armBytes k).take 20)

theorem enum_decode :
    row (armBytes 0) enumLayout = some (armRead 0,[]) ∧
    openRow ((armBytes 0).set 7 1) enumLayout ∧ openRow ((armBytes 0).set 1 2) enumLayout ∧
    openRow (armBytes 2) enumLayout ∧ openRow (armBytes 0) {enumLayout with enums := [(11,⟨[[1]],false,0⟩)]} ∧
    openRow [0,0,29,2,12,8,0,0] enumLayout ∧
    V31.supported [] {action := armRead 0} = false := by
  repeat' apply And.intro
  all_goals decide +kernel

-- The first block copies a by-value parameter into a local and switches
-- on the tag of the second copy. Change either load to a borrow or
-- change just the ownership place of the reload.
def copiedEntry (borrowFirst borrowSecond : Bool) (slot : Nat) : Bool :=
  let load := fun d s (borrow : Bool) =>
    (if borrow then [1,0,d,0,s,0,1] else [1,2,d,0,s,0]) ++ [0,34,d,s,0,0,0]
  let bytes := [0,0,4] ++ load 3 1 borrowFirst ++ [0,0,35,0,0,3,0,0] ++
    (load 8 0 borrowSecond).set 4 slot ++ [0,0,29,2,11,8,0,0,2,2,0,2,0,1,1,2,3,0]
  let l := {enumLayout with
    stop := bytes.length, regs := enumLayout.regs.set 3 8, enums := [(11,⟨[[],[]],true,0⟩)]}
  match (V31.blockAt l 4 0).run bytes with
  | some (b,[]) => (b.enumRole matches .copied) &&
      (b.body.map Instruction.action == [.copy (.reg 3) (.slot 1) false,
        .copy (.slot 0) (.reg 3) false, .copy (.reg 8) (.slot 0) false, .enumTag 2 8 11 8])
  | _ => false

theorem copied_decode :
    copiedEntry false false 0 = true ∧ copiedEntry true false 0 = false ∧
    copiedEntry false true 0 = false ∧ copiedEntry false false 1 = false := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem copied_refusal :
    let accept := V31.EnumRole.copied.entry
    accept ⟨[[],[]],true,0⟩ 2 0 = true ∧ accept ⟨[[],[]],false,0⟩ 2 0 = false ∧
    accept ⟨[[],[]],true,4⟩ 2 0 = false ∧ accept ⟨[[],[0]],true,0⟩ 2 0 = false ∧
    accept ⟨[[],[]],true,0⟩ 4 0 = false ∧ accept ⟨[[],[]],true,0⟩ 2 1 = false := by
  decide +kernel

def choice : V31.EnumSwitch := ⟨0,11,1,0,3,8,4,8,[1,1],[(0,1),(1,2)],3⟩

def branches (d : V31.EnumSwitch) (read tail : Action) : V31.Image :=
  let code : Code := [
    (⟨0,0,0⟩,{action := .copy (.reg 3) (.slot 1) false}),
    (⟨0,0,1⟩,{action := .copy (.slot 0) (.reg 3) false}),
    (⟨0,0,2⟩,{action := .copy (.reg 8) (.slot 0) false}),
    (⟨0,0,3⟩,{action := .enumTag 4 8 11 8}),
    (⟨0,0,4⟩,{action := .switch 4 d.cases 3}),
    (⟨0,1,0⟩,{action := read}), (⟨0,1,1⟩,{action := .ret 2}),
    (⟨0,2,0⟩,{action := .literal 5 0}), (⟨0,2,1⟩,{action := tail}),
    (⟨0,3,0⟩,{action := .trap 8})]
  ⟨[],0,0,[],code,some (1,11,[1,1])⟩

theorem enum_refusal :
    let check := fun d a t => V31.EnumSwitch.validate d (branches d a t)
    check choice (armRead 0) (.ret 5) = true ∧ check choice (armRead 1) (.ret 5) = false ∧
    check choice (armRead 0) (.jump 1) = false ∧ check choice (armRead 0) (.jump 3) = false ∧
    check {choice with cases := [(0,1)]} (armRead 0) (.ret 5) = false ∧
    check {choice with cases := [(0,1),(1,1)]} (armRead 0) (.ret 5) = false ∧
    check {choice with cases := [(0,1),(1,3)]} (armRead 0) (.ret 5) = false := by
  dsimp only
  repeat' apply And.intro
  all_goals decide +kernel

theorem inactive_payload :
    let s : State := ⟨0,⟨1,0,fun _ => some (.variant 11 1 [.word 7])⟩,[]⟩
    execute [] context.mode s context.memory {action := armRead 0} = .request ((armBytes 0).take 20) ∧
    execute [] context.mode s context.memory {action := armRead 1} =
      .tick (.run (write s 2 7)) context.memory := ⟨rfl,rfl⟩

theorem data_frames :
    V31.plainTypes [.number ⟨8,false⟩,.record 2,.tuple [0,1],.buffer 2,.enumeration 4,
                     .record 5,.array 5 1,.record 6]
      [(2,some [0]),(4,some [4]),(5,none)] =
        [true,true,true,true,false,false,false,false] ∧
    openRow [0,0,1,0,9,0,0] {vecLayout with consts := [⟨9,2,none⟩]} ∧
    (row [0,0,1,2,9,0,0] {vecLayout with consts := [constRow .fnSummary,
      constRow (.scalar (.number ⟨8,false⟩) 3)]}).any (fun p => p.1 matches .effect _) ∧
    row [0,0,24,6,10,1,2,0,0] dataLayout = some (.make 6 (.record 10) [2],[]) ∧
    row [0,0,25,7,7,2,2,2,0,0] dataLayout = some (.make 7 .tuple [2,2],[]) ∧
    row [0,0,27,2,6,6,0,0,0] dataLayout = some (.extract 2 (.reg 6) [(.record 10,0)],[]) ∧
    row [0,0,28,8,11,1,1,2,0,0] dataLayout = some (.make 8 (.variant 11 1) [2],[]) ∧
    row [0,0,29,2,11,8,0,0] dataLayout = some (.enumTag 2 8 11 8,[]) ∧
    row [0,0,30,2,11,1,0,8,0,0] dataLayout = some (.variantRead 2 11 (.reg 8) 1 0 [0,0,30,2,11,1,0,8],[]) ∧
    row [0,0,39,9,1,97,0,0] dataLayout = some (.strConst 9 [97],[]) ∧
    row [0,0,40,1,9,0,0] dataLayout = some (.strLen 1 9,[]) ∧
    row [0,0,42,4,9,9,0,0] dataLayout = some (.strEq 4 9 9,[]) ∧
    row [0,0,0,5,2,8,0,0,0] = some (.literal 5 0,[]) ∧
    row [0,0,4,5,5,2,5,0,0] = some (.fp (.reg 5) (.neg .f32 5),[]) ∧
    openRow [0,0,5,5,5,20,5,5,0,0] ∧
    openRow [0,0,6,2,5,0,4,5,0,0] ∧
    openRow [0,0,35,0,2,1,0,2,3,2,0,0,0,0] ∧
    openRow [0,0,24,6,10,1,2,0,0] {dataLayout with compact := [10]} ∧
    openRow [0,0,28,8,11,1,1,2,0,0] {dataLayout with compact := [11]} ∧
    openRow ([0,0,35] ++ vecField ++ [0,0,0]) {vecLayout with compact := [7]} := by
  repeat' apply And.intro
  all_goals decide +kernel

def byteRow := [0,1,7,43,2,9,1,0,9,3]
def dropRow := [1,9,0,0,0,0,0,0,36,0,0,0]
def localLayout := {dataLayout with slots := [9], drops := [0]}

theorem string_decode :
    row byteRow dataLayout = some (.guard (.strByte 2 9 1) .checked,[⟨7,8,.bounds⟩]) ∧
    row (byteRow.set 7 1) dataLayout = some (.guard (.strByte 2 9 1) .proved,[⟨7,8,.bounds⟩]) ∧
    openRow (byteRow.set 4 1) dataLayout ∧ openRow (byteRow.set 5 0) dataLayout ∧
    openRow (byteRow.set 6 2) dataLayout ∧ row (byteRow.set 7 3) dataLayout = none ∧
    row [0,0,43,2,9,1,2,7,0,0] dataLayout = none ∧
    openRow [0,0,41,9,9,1,3,0,0,0] dataLayout ∧
    openRow [0,0,41,9,9,1,3,1,0,0] dataLayout ∧
    openRow [0,0,45,0,0,9,0,0] localLayout := by decide +kernel

theorem drop_decode :
    row dropRow localLayout = some (.drop 0,[]) ∧
    openRow dropRow dataLayout ∧ openRow (dropRow.set 3 1) localLayout ∧
    openRow [1,9,0,0,1,1,0,9,0,0,0,36,0,0,0] localLayout ∧
    openRow [1,9,1,0,0,0,0,0,0,0,36,0,0,0] localLayout ∧
    openRow [1,9,0,0,0,0,1,1,0,36,0,0,0] localLayout ∧
    V31.plainTypes [.text,.buffer 0,.slice 0,.record 2,.tuple [0,1],.other,.record 3]
      [(2,some [3]),(3,none)] true = [true,true,false,false,true,false,false] := by
  decide +kernel

def dropped : Code :=
  [(⟨0,0,0⟩,{action := .bufLen 3 0 (.word 8)}), (⟨0,0,1⟩,{action := .drop 0}),
   (⟨0,0,2⟩,{action := .guard (.bufGet 2 0 1 8) .checked})]

theorem stale_drop :
    let t := release (write guardState 3 2) 0
    ReachableAt dropped initial ⟨0,0,2⟩ t context ∧ word t 3 = some 2 ∧
      ¬ Precondition (.bufGet 2 0 1 8) t context.memory := by
  exact ⟨⟨walk_reachable (n := 2) rfl,rfl⟩,rfl,
    fun ok => Bool.false_ne_true ((passes_iff (w := context)).mpr ok)⟩

def textState : State :=
  ⟨0,⟨0,0,fun
    | .reg 9 => some (.text [195,169])
    | .reg 1 => some (.word 1)
    | _ => none⟩,[]⟩

-- A byte within a UTF-8 character is readable. After replacing the
-- string, the old length does not justify that same byte index.
theorem stale_string :
    let s := write textState 3 2
    let t := s.write (.reg 9) (.text [])
    execute [] context.mode textState context.memory {action := .strLen 3 9} = .tick (.run s) context.memory ∧
      (Check.strByte 2 9 1).eval s context.memory = some (.ok (write s 2 169,context.memory)) ∧
      word t 3 = some 2 ∧ (Check.strByte 2 9 1).eval t context.memory = some (.error 3) ∧
      ¬ Precondition (.strByte 2 9 1) t context.memory := by
  exact ⟨rfl,rfl,rfl,rfl,fun ok => Bool.false_ne_true ((passes_iff (w := context)).mpr ok)⟩

def callRow := [0,0,69,1,5,1,0,3,0,0,0]
def direct (g : Nat) := Action.direct 1 64 g [⟨.reg 3,[],0,.leaf (.word 64)⟩] (callRow.take 9)
def helper (g : Nat) (a : Action) : V31.Body :=
  ⟨g,some 1,[(⟨g,0,0⟩,{action := a}), (⟨g,0,1⟩,{action := .ret 1})],none⟩
def leaf := helper 5 (.literal 1 0)
def nested := helper 4 (direct 5)

theorem call_decode :
    row callRow = some (.effect (callRow.take 9),[]) ∧ openRow (callRow.set 8 1) ∧
    openRow (callRow.set 8 2) ∧ openRow (callRow.set 2 72) ∧
    (V31.resolveCall [(5,1)] {action := direct 5}).action = .pureOpaque 1 64 ∧
    (V31.resolveCall [(5,2)] {action := direct 5}).action = direct 5 ∧
    V31.closeCalls [nested,leaf] 1 = [(5,1)] ∧ V31.closeCalls [nested,leaf] 2 = [(4,1),(5,1)] ∧
    (V31.descendants [helper 0 (direct 4),nested,leaf,helper 6 (.literal 1 2)] 0).map V31.Body.id =
      [4,5] := by decide +kernel

theorem call_denied :
    V31.closeCalls [nested] 2 = [] ∧ V31.closeCalls [nested,helper 5 (direct 4)] 3 = [] ∧
    V31.closeCalls [helper 5 (direct 5)] 2 = [] ∧
    V31.closeCalls [nested,{leaf with readArity := none}] 2 = [] ∧
    V31.closeCalls [nested,helper 5 (.trap 4)] 2 = [] ∧
    V31.closeCalls [nested,helper 5 (.effect [12])] 2 = [] ∧
    V31.closeCalls [nested,helper 5 (.guard (.strByte 2 9 1) .proved)] 2 = [] ∧
    V31.closeCalls [nested,helper 5 (.guard (.strByte 2 9 1) .checked)] 2 = [] := by
  decide +kernel

-- Even a call to a literal-returning function cannot supply a trusted
-- index. The allowed result equal to the byte length defeats the edit.
def afterCall : Code :=
  [(⟨0,0,0⟩,V31.resolveCall (V31.closeCalls [leaf] 1) {action := direct 5}),
   (⟨0,0,1⟩,{action := .guard (.strByte 2 9 1) .checked})]
def byteRequest : Request := ⟨⟨0,0,1⟩,0,.strByte 2 9 1,none,[]⟩

theorem unknown_return : ¬ Authorized afterCall [byteRequest] (.run textState,context) := by
  have hit : fetch afterCall (point textState) = some {action := .pureOpaque 1 64} := rfl
  have reached : Reachable afterCall (.run textState,context) (.run (write textState 1 2),context) :=
    .step .start (pure_register hit rfl context (.word 2))
  apply refused (r := byteRequest) _ (.head _)
  refine ⟨_,_,⟨reached,rfl⟩,iff_of_false ?_ Bool.false_ne_true⟩
  exact fun ok => Bool.false_ne_true ((passes_iff (w := context)).mpr ok)

-- The native fixture preserves the type prefix, enum declaration and
-- entry frame. Decode Pair's separate struct declaration from the same
-- v33 link so both string projections have an independent field type.
def pairDecl := [2,2,1,120,4,0,0,1,121,4,0,0,2,0,0,0,0,0,0,0]

def enumImage (bytes : List Nat) (record : List Nat := pairDecl) : Option V31.Image :=
  let read : Oath.BIR.Wire.Read V31.Image := do
    let types ← V31.typeTable
    let some layout := (← V31.enumDef types.length).layout | failure
    let records ← if types.contains (.record 2) then do
      let some (decl,[]) := (V31.structDef types.length).run record | failure
      let some fields := decl.layout types | failure
      pure [fields]
    else pure []
    let tables : V31.Tables := {types,enums := [layout],records}
    let frame ← V31.frameAt bytes.length tables 0 0
    let b := frame.fn.body tables
    return ⟨[],2,0,[frame.range],b.code,b.enumInput⟩
  match read.run bytes with
  | some (p,[]) => some p
  | _ => none

def enumFrame (d : V31.EnumSwitch) (bytes : List Nat) : Bool :=
  (enumImage bytes).any d.validate

def recordFrame (bytes : List Nat) : Option V31.Body :=
  let read : Oath.BIR.Wire.Read V31.Body := do
    let types ← V31.typeTable
    let structs ← V31.vector (V31.structDef types.length)
    let tables : V31.Tables := {
      types,records := structs.filterMap (V31.StructDef.layout types),
      droppable := V31.plainTypes types (V31.nominals types structs []) true}
    return (← V31.frameAt bytes.length tables 0 0).fn.body tables
  match read.run bytes with
  | some (b,[]) => some b
  | _ => none

def borrowFrame (bytes : List Nat) : Bool :=
  (recordFrame bytes).any fun b =>
    let atPc := fun k pc => (fetch b.code ⟨0,k,pc⟩).map fun i => (i.action,i.fields)
    decide (atPc 0 3 = some (.bufLen 2 1 (.object namedType),[]) ∧
      atPc 2 6 = some (.borrow 13 1 11 namedType,[]))

-- Track.weights.len() supplies a divisor. The read of xs[i] still has
-- its own guard and two distinct bounds fields in the linked frame.
def trackFrame (bytes : List Nat) : Bool :=
  (recordFrame bytes).any fun b =>
    let atPc := fun pc => (fetch b.code ⟨0,2,pc⟩).map fun i => (i.action,i.fields)
    decide (atPc 1 = some (.guard (.load 5 1 4 ⟨32,.slice none⟩) .proved,
        [⟨403,404,.ownership⟩,⟨413,414,.bounds⟩]) ∧
      atPc 2 = some (.fp (.reg 6) (.convert .f32 .f64 5),[]) ∧ atPc 4 = some (.pureOpaque 8 64,[]) ∧
      atPc 5 = some (.fp (.reg 9) (.fromInt .f64 ⟨64,false⟩ 8),[]) ∧
      atPc 6 = some (.fp (.reg 10) (.binary .f64 19 6 9),[]))

-- The linked function bitcasts an unsigned word to f32, takes its square
-- root, splats, multiplies, compares, selects and sums, then reads the bits.
def laneBody (bytes : List Nat) : Option V31.Body :=
  let read : Oath.BIR.Wire.Read V31.Body := do
    let tables : V31.Tables := {types := ← V31.typeTable}
    return (← V31.frameAt bytes.length tables 0 0).fn.body tables
  match read.run bytes with
  | some (b,[]) => some b
  | _ => none

def laneFrame (bytes : List Nat) : Bool :=
  (laneBody bytes).any fun b =>
    let atPc := fun pc => (fetch b.code ⟨0,0,pc⟩).map fun i => (i.action,i.fields)
    let lanes := fun pc dst op => (fetch b.code ⟨0,0,pc⟩).any fun i =>
      let raw := (bytes.drop i.first).take (i.stop-i.first)
      decide (i.action = .simd (.reg dst) ⟨.f32,8⟩ op raw ∧ i.fields = [])
    decide (atPc 1 = some (.fp (.reg 1) (.bitcast .f32 0),[]) ∧
      atPc 2 = some (.fp (.reg 2) (.math .f32 0 1),[]) ∧
      atPc 16 = some (.fp (.reg 14) (.bitcast .f32 13),[])) &&
      lanes 3 3 (.splat 2) && lanes 7 6 (.binary 18 4 5) && lanes 11 9 (.binary 25 7 8) &&
      lanes 14 12 (.select 9 10 11) && lanes 15 13 (.reduceAdd 12)

-- The compiled suite also exercises the controls on full linked frames.
def tests : IO Unit := do
  for step in [[0,1,2,3,0], [1,1,2,3,4], [2,1,2], [3,1,2,0,3,1,4], [3,1,2,1,0], [4,1,2]] do
    require "fork protocol is opaque" (openRow ([0,0,127] ++ step ++ [0,0]))
  require "malformed fork step" ((row [0,0,127,5,0,0]).isNone &&
    (row [0,0,127,3,1,2,2,0,0,0]).isNone)
  let rows ← Checks.faultBytes "borrow"
  require "linked vector borrow: record declarations, ownership, index and both modes"
    (borrowFrame rows && !borrowFrame (rows.set 31 5) && !borrowFrame (rows.set 44 3) &&
      !borrowFrame (rows.set 761 12) && !borrowFrame (rows.set 783 10) &&
      !borrowFrame (rows.set 771 0) && !borrowFrame (rows.set 785 0))
  let lanes ← Checks.faultBytes "lanes"
  require "linked float bitcasts, math and SIMD: register, kind, mask shape and operand checks"
    (laneFrame lanes && !laneFrame (lanes.set 238 3) && !laneFrame (lanes.set 247 9) &&
      !laneFrame (lanes.set 258 0) && !laneFrame (lanes.set 304 0) && !laneFrame (lanes.set 12 4) &&
      !laneFrame (lanes.set 394 10) && !laneFrame (lanes.set 408 1) && !laneFrame (lanes.set 423 0))
  let track ← Checks.faultBytes "track"
  require "linked nested length: declaration, path and representation"
    (trackFrame track && !trackFrame (track.set 34 4) && !trackFrame (track.set 463 0) &&
      !trackFrame (track.set 466 1) && !trackFrame (track.set 40 5))
  require "linked float load, widening and division: own bounds, result and operand types"
    (!trackFrame (track.set 403 0) && !trackFrame (track.set 413 0) &&
      !trackFrame (track.set 422 2) && !trackFrame (track.set 489 8))
  let pick ← Checks.faultBytes "enum"
  let pickFrame := enumFrame ⟨0,1,0,1,0,6,11,8,[1,1,0],[(0,4),(1,5),(2,6)],8⟩
  require "linked enum, switch width and ordered cases"
    (pickFrame pick && !pickFrame (pick.set 395 1) && !pickFrame (pick.set 399 0))
  require "wrong active variant in the place alone and in both copies"
    (!pickFrame (pick.set 547 1) && !pickFrame ((pick.set 536 1).set 547 1))
  require "another jump to an arm or the fallback"
    (!pickFrame (pick.set 610 4) && !pickFrame (pick.set 610 8))
  let light ← Checks.faultBytes "light"
  let byValue := enumFrame ⟨0,1,0,1,0,4,7,8,[0,0,0],[(0,4),(1,5),(2,6)],8⟩
  require "linked fieldless enum: Copy flag, alignment, parameter and local slot kinds"
    (byValue light && !byValue (light.set 35 0) && !byValue (light.set 33 4) &&
      !byValue (light.set 197 4) && !byValue (light.set 211 1))
  require "copied switch: ownership root, tag source and default target"
    (!byValue (light.set 269 0) && !byValue (light.set 285 0) && !byValue (light.set 298 4))
  let src ← Checks.faultBytes "owned/cells"
  let dst := edit src
  let some p := V31.decode src | throw (IO.userError "missing v33 cells")
  let some q := V31.decode dst | throw (IO.userError "missing v33 candidate")
  require "v32 batch refused" ((V31.decode (src.set 4 32)).isNone &&
    !validate batch (src.set 4 32) (dst.set 4 32))
  require "simultaneous v33 arithmetic and indexed store/load"
    (validate batch src dst && validate batch.reverse src dst)
  require "exact v33 occurrence and byte set"
    (!validate wrongSite src dst && !validate wrongRole src dst && !validate wrongEnd src dst &&
     !validate batch src (hidden dst) && !validate batch src (dst.set 540 0) &&
     !validate (load::batch) src dst)
  require "one failing check in a batch"
    (observe p.code (input 2) 9 remainder == some (remainder.site,true) &&
     observe p.code (input 2) 12 store == some (store.site,true) &&
     observe p.code (input 2) 18 load == some (load.site,false) &&
     isGap p.code (input 2) 19 == some (false,some 13) &&
     isGap q.code (input 2) 19 == some (true,some 13))
  let nest ← Checks.faultBytes "owned/nest"
  let some f := V31.decode nest | throw (IO.userError "missing v33 nested loop")
  require "third visit to the same loop instruction"
    (validate [loopStore] nest (nest.set 883 1) &&
     observe f.code (input 3) 24 loopStore == some (loopStore.site,true) &&
     observe f.code (input 3) 39 loopStore == some (loopStore.site,true) &&
     observe f.code (input 3) 54 loopStore == some (loopStore.site,false))

end Checks.Multisite
