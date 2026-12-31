import Checks.Arrays
import Oath.BIR.Generic.Loans

/- The Vec fixtures keep the v33 type prefix, the Vec declaration and
   the linked entry frame, as for borrow and track. The mutable slice
   fixture is the entire link. All deterministic prefixes go through
   the ordinary packet dispatcher. -/
namespace Checks.Storage
open Oath.BIR.Generic Multisite
set_option backward.match.sparseCases false

def bytes (n : Nat) := Datum.buffer (.word 8) n (fun i => .word (i+10))
def records (n : Nat) :=
  Datum.buffer (.object namedType) n (fun i => .record 1 [.text [17],.word (i+3)])

def unsupported (s : State) (m : Memory) (a : Action) : Bool :=
  execute [] .contract s m {action := a} matches .tick (.stop _ .unsupported) _

def getByte (slot : Nat) (b : Oath.BIR.Bounds := .checked) :=
  Action.guard (.bufGet 2 slot 0 8) b
def setByte (slot : Nat) (b : Oath.BIR.Bounds := .checked) :=
  Action.guard (.bufSet slot 0 1 8) b

def badBuffers : Bool :=
  let bad := fun v i x => unsupported (Arrays.sample v i x) .empty
  let obj := Action.borrow 2 0 0 namedType
  let forged := fun v => Datum.buffer (.object namedType) 2 (fun _ => v)
  [Datum.text [0,1],.owned 8 2 id,.slice 8 [0,1],.buffer (.word 16) 2 (.word ·),
    bytes (2^64),records 2,.loan 0,.bufferRef 0 (.word 8)].all (fun v =>
      bad v 0 42 (getByte 0) && bad v 0 42 (setByte 0) && bad v 0 42 (.bufLen 2 0 (.word 8)) &&
      bad v 0 42 (.bufField 2 0 (.word 8))) &&
    bad (bytes 2) 1 256 (setByte 0) &&
    bad (.buffer (.word 8) 2 (fun _ => .word 256)) 0 42 (getByte 0) &&
    bad (.buffer (.word 8) 2 (fun _ => .other [])) 0 42 (getByte 0) &&
    bad (bytes 2) (2^64) 0 (getByte 0) && bad (bytes 2) (2^64) 0 (setByte 0) &&
    bad (bytes 2) 1 42 (getByte 0 (.indexMax 1)) && bad (bytes 2) 1 42 (setByte 0 (.indexMax 0)) &&
    bad (bytes 2) 0 42 (.guard (.load 2 0 0 bytes2) .checked) &&
    bad (bytes 2) 0 42 (.guard (.bufSet 0 0 1 8 true) .checked) &&
    bad (records 2) (2^64) 0 obj && bad (records 2) 0 0 (.borrow 2 0 0 (.record 3 1 [.text,.word 64])) &&
    bad (forged (.word 0)) 0 0 obj && bad (forged (.record 1 [.word 1])) 0 0 obj &&
    bad (forged (.record 2 [.text [],.word 1])) 0 0 obj &&
    bad (forged (.record 1 [.text [],.loan 0])) 0 0 obj &&
    bad (forged (.record 1 [.text [256],.word 0])) 0 0 obj &&
    bad (forged (.record 1 [.text [],.word (2^64)])) 0 0 obj &&
    bad (forged (.loan 0)) 0 0 obj && bad (forged (.text [0,1])) 0 0 obj &&
    unsupported (Arrays.sample (bytes 2) 1 1) .empty (.guard (.bufGet 2 0 7 8) .checked) &&
    unsupported (Arrays.sample (bytes 2) 1 1) .empty (.guard (.bufSet 0 0 7 8) .checked)

def boundary (a : Action) :=
  let p : Code := [(⟨0,0,0⟩,{action := a,origin := some 11})]
  Scalars.run p (.run (Arrays.sample (bytes 2) 2 8),Scalars.contract) 1

theorem invalid :
    badBuffers = true ∧ boundary (getByte 0) = some (.trap 3 (some 11)) ∧
      boundary (setByte 0) = some (.trap 3 (some 11)) ∧
      boundary (getByte 0 .proved) = some (.gap (some 11)) ∧
      boundary (setByte 0 .proved) = some (.gap (some 11)) := by
  repeat' apply And.intro
  all_goals decide +kernel

def maximum (row : List Nat) (offset : Nat) := row.take offset ++ [2,1] ++ row.drop (offset+1)

def malformed : Bool :=
  let sibling := {vecLayout with records := [(7,[2,2])]}
  let wrong := {vecLayout with records := [(7,[1])]}
  let readonly := {vecLayout with slotKinds := [4]}
  let shared := {vecLayout with slotKinds := [5]}
  let len := [0,0,53,3,0] ++ vecField ++ [0,0]
  let field := [0,0,35] ++ vecField ++ [0,0,0]
  [sibling,wrong].all (fun l => openRow vecGet l && openRow vecSet l && openRow len l) &&
    openRow [0,0,51,0,1,0,0] && openRow (len.set 3 2) &&
    openRow (vecGet.set 4 3) && openRow (vecSet.set 9 2) &&
    openRow vecSet {vecLayout with regs := vecLayout.regs.set 2 1} &&
    (row (maximum vecGet 12)).isNone && (row (maximum vecSet 11)).isNone &&
    (row vecSet readonly).isNone && (row field readonly).isNone && openRow field shared &&
    openRow borrowRow {rowsLayout with slotKinds := [5]} &&
    decide (row vecGet readonly = some (.guard (.bufGet 2 0 1 8) .checked,[⟨12,13,.bounds⟩]) ∧
      row vecRead shared = some (.bufField 0 0 (.word 8) true,[]) ∧
      row vecSet shared = some (.guard (.bufSet 0 1 2 8 true) .checked,[⟨11,12,.bounds⟩]))

theorem rows : malformed = true := by decide +kernel

-- These rows end in two one-byte source offsets. A deferred operation
-- must retain everything before them, including the ownership operand.
def deferred (wire : List Nat) (l : V31.Layout) :=
  decide (row wire l = some (.effect (wire.take (wire.length-2)),[]))

def vecLen := [0,0,53,3,0] ++ vecField ++ [0,0]

def parameterRows : Bool :=
  let pair := {vecLayout with records := [(7,[0,1])],regs := [2,1,3]}
  let scalar := {vecLayout with slots := [1],regs := [2,1,1]}
  let ref := {scalar with types := vecTypes ++ [.mutRef 1],slots := [6],slotKinds := [4]}
  let field := [0,0,35,0,1,1,0,0,2,0,0]
  let fieldLayout := {pair with regs := [2,1,0]}
  ([pair,scalar].all fun l =>
    let shared := {l with slotKinds := [5]}
    deferred Arrays.bindRow shared && deferred Arrays.loadWhole shared &&
      (row Arrays.bindRow {l with slotKinds := [4]}).isNone) &&
    deferred field {fieldLayout with slotKinds := [5]} &&
    (row field {fieldLayout with slotKinds := [4]}).isNone &&
    deferred [0,0,35,0,1,3,1,1,2,0,0] ref &&
    ([borrowLayout,rowsLayout].all fun l =>
      let shared := {l with slotKinds := [5]}
      deferred vecRead shared && deferred vecLen shared &&
        deferred [0,0,53,3,0,0,0,0,0] {shared with slots := [2]}) &&
    decide (row vecLen {vecLayout with slotKinds := [5]} = some (.bufLen 3 0 (.word 8) true,[]))

theorem parameter_rows : parameterRows = true := by decide +kernel

-- mut v: Vec<Row>, xs: [u8], i: u64. Both open requests in v.len()
-- can resume, so the subsequent checked xs[i] still needs a proof.
def objectCode : Code :=
  let load := [1,2,2,0,1,1,2,1,6,0,0,34,2,1,1,2,1,6,0,0,0]
  let wire := vecRead ++ vecLen ++ load
  let l := {rowsLayout with
    types := rowsLayout.types ++ [.number ⟨8,false⟩,.slice 6]
    slots := [3,7],slotKinds := [5,4],regs := [2,1,6,1],stop := wire.length}
  match (Oath.BIR.Wire.many 3 (V31.instruction l l.locals)).run wire with
  | some (ops,[]) => ops.zipIdx.map fun (op,j) => (⟨0,0,j⟩,op.instruction)
  | _ => []

def objectStart : State := ⟨0,⟨0,0,fun
  | .slot 0 => some (.buffer (.object rowType) 1 (fun _ => .record 8 [.word 7,.word 0,.word 2]))
  | .slot 1 => some (.slice 8 [42])
  | .reg 1 => some (.word 1)
  | _ => none⟩,[]⟩

def sliceGuard : Batch.Request :=
  ⟨⟨0,0,2⟩,0,.load 2 1 1 ⟨8,.slice none⟩,none,[⟨41,42,.ownership⟩,⟨50,51,.bounds⟩]⟩

theorem object_guard :
    (fetch objectCode sliceGuard.site).any (fun i =>
      decide (i.action = .guard sliceGuard.check .checked ∧ i.fields = sliceGuard.fields)) = true ∧
    ¬ Batch.Authorized objectCode [sliceGuard] (.run objectStart,context) := by
  let t := objectStart.write (.reg 0) (.bufferRef 0 (.object rowType))
  let u := write t 3 1
  let w := {context with history := [.interaction (point objectStart) (vecRead.take 18) []]}
  let z := {w with history := .interaction (point t) (vecLen.take 10) [] :: w.history}
  have one : Reachable objectCode (.run objectStart,context) (.run t,w) :=
    .step .start ⟨Reply.mk (.resume t.frame.get) context.memory.heap [] [],rfl⟩
  have two : Reachable objectCode (.run objectStart,context) (.run u,z) :=
    .step one ⟨Reply.mk (.resume u.frame.get) w.memory.heap [] [],rfl⟩
  refine ⟨by decide +kernel,refused (r := sliceGuard) ?_ (.head _)⟩
  refine ⟨u,z,⟨two,rfl⟩,iff_of_false ?_ Bool.false_ne_true⟩
  exact fun ok => Bool.false_ne_true ((passes_iff (w := z)).mpr ok)

-- Equal contents in two different slots do not make those slots aliases.
def siblings : Bool :=
  let a := bytes 2
  let s : State := ⟨0,⟨0,0,fun
    | .slot 0 | .slot 1 => some a
    | .reg 0 => some (.word 1)
    | .reg 1 => some (.word 37)
    | .reg 3 => some (.word 0)
    | _ => none⟩,[]⟩
  let p : Code := [(⟨0,0,0⟩,{action := setByte 0}),(⟨0,0,1⟩,{action := getByte 0}),
    (⟨0,0,2⟩,{action := .guard (.bufGet 4 0 3 8) .checked}),
    (⟨0,0,3⟩,{action := .guard (.bufGet 5 1 0 8) .checked}),
    (⟨0,0,4⟩,{action := .bufLen 6 0 (.word 8)}),(⟨0,0,5⟩,{action := .drop 0}),
    (⟨0,0,6⟩,{action := .bufLen 7 1 (.word 8)})]
  match walk p (.run s,Scalars.contract) 7 with
  | some (.run t,w) => decide (word t 2 = some 37 ∧ word t 4 = some 10 ∧ word t 5 = some 11 ∧
      word t 6 = some 2 ∧ word t 7 = some 2) && (t.frame.get (.slot 0)).isNone &&
      unsupported t w.memory (getByte 0) && unsupported t w.memory (setByte 0) &&
      unsupported t w.memory (.copy (.reg 9) (.slot 0) true)
  | _ => false

theorem independent : siblings = true := by decide +kernel

def memory (k : LoanKind) : Memory := ⟨id,⟨1,.single ⟨16,4,8,2,k⟩,[]⟩,[]⟩
def parent : State := ⟨9,⟨0,0,fun
  | .slot 2 => some (.loan 0)
  | .reg 0 => some (.word 2)
  | .reg 3 => some (.word 45)
  | _ => none⟩,[]⟩
def call (x : Nat) : Reply :=
  let args : Values := fun
    | .slot 0 => some (.loan 1)
    | .slot 1 => some (.word 1)
    | .slot 2 => some (.word x)
    | _ => none
  ⟨.invoke 0 1 parent.frame.get args,id,[],[.lend 0 1 2 0]⟩
def enter (k : LoanKind) (x : Nat) :=
  Packets.machine.next (i := (.run parent,{memory := memory k})) (Packets.Op.request [9]) (call x)

def scopedAccess (k : LoanKind) (t slot : Nat) : Action :=
  match k with
  | .buffer => .guard (.bufGet 2 slot t 8 true) .checked
  | .sequence => .guard (.load 2 slot t ⟨8,.loan⟩) .checked

def scopeCases (k : LoanKind) : Bool := Id.run do
  let (.run s,w) := enter k 87 | return false
  let m := w.memory
  let some r := m.region 1 0 k | return false
  let probe := scopedAccess k 0
  let test := {Arrays.sample (.loan 1) 1 87 with saved := s.saved}
  let alias := test.write (.slot 1) (.loan 1)
  unless unsupported parent m (probe 2) && unsupported alias m (probe 1) &&
      (m.loans.lend 0 0 1 1).isNone && (m.loans.lend 1 1 2 1).isNone &&
      (m.loans.close 0).isNone && (m.loans.close 2).isNone do return false
  let a := match k with
    | .buffer => Action.guard (.bufSet 0 0 1 8 true) .checked
    | .sequence => .guard (.store 0 0 1 ⟨8,.loan (some 2)⟩) .checked
  let .tick (.run after) written := execute [] .contract test m {action := a} | return false
  let .tick (.stop _ (.trap 3 (some 6) none)) unwound :=
    execute [] .contract after written {action := .trap 3,origin := some 6} | return false
  let some closed := written.loans.close 1 | return false
  let restored := {written with loans := closed}
  let some again := closed.lend 0 1 2 0 | return false
  let .tick (.run done) _ := execute [] .contract parent restored {action := probe 2} | return false
  return decide (r = ⟨17,2,8,0,k⟩ ∧ word done 2 = some 87 ∧ written.heap 17 = 17 ∧
      written.heap 18 = 87 ∧ written.heap 19 = 19 ∧ closed.next = 2 ∧ again.next = 3) &&
    (closed.close 1).isNone && (again.rights.live 1).isNone && (again.rights.live 2).isSome &&
    unsupported after restored (probe 0) && unsupported after restored a &&
    unsupported after written.leave (probe 0) && unsupported after unwound (probe 0) &&
    (unwound.region 0 2 k).isSome && unwound.heap 18 == 87 && unwound.loans.next == 2 &&
    unwound.callers.isEmpty && unwound.loans.saved.isEmpty &&
    s.saved.length == 1

def loanErrors : Bool :=
  let a : Region := ⟨10,4,8,0,.sequence⟩
  let b : Region := ⟨14,2,8,1,.buffer⟩
  let s := Arrays.sample (.loan 0) 1 13
  let m : Memory := ⟨id,⟨1,.single a,[]⟩,[]⟩
  let bad := fun t => unsupported s m (.guard (.store 0 0 1 t) .checked)
  let invalid := {call 71 with permissions := [.lend 0 0 1 0,.lend 0 0 1 1],heap := fun _ => 99}
  let failure := Packets.machine.next (i := (.run s,{memory := m})) (Packets.Op.request [7]) invalid
  (Rights.pair a b).isSome && (Rights.pair a {b with base := 13}).isNone &&
    (Rights.pair a a).isNone && bad ⟨16,.loan⟩ && bad ⟨8,.loan (some 3)⟩ && bad ⟨8,.owned 4⟩ &&
    unsupported s m (scopedAccess .buffer 0 0) && unsupported s .empty (scopedAccess .sequence 0 0) &&
    (failure.1 matches .stop _ .unsupported) && failure.2.memory.heap 10 == 10

theorem scopes : scopeCases .sequence = true ∧ scopeCases .buffer = true ∧ loanErrors = true := by
  repeat' apply And.intro
  all_goals decide +kernel

-- Substitute a whole-slot Drop for the equally sized initial Take in
-- transfer. Only the move parameter owns the released value.
def sinkDrop (data : List Nat) : Bool := Id.run do
  let dropped := data.take 337 ++ [1,9,0,0,0,0,0,1,2,36,0] ++ data.drop 348
  let some b := recordFrame dropped | return false
  let some (.run s,w) := walk b.code (Arrays.start 0 [bytes 2,.word 1,.word 87]) 1 | return false
  return (s.frame.get (.slot 0)).isNone && unsupported s w.memory (.bufLen 0 0 (.word 8)) &&
    [4,5].all fun k => (recordFrame (dropped.set 255 k)).any fun frame =>
      (fetch frame.code ⟨0,0,0⟩).any (fun i => i.action matches .effect _)

-- transfer(move v: Vec<u8>, i: u64, x: u8) moves v to w, then stores
-- and reloads w[i] inside the length guard. Both exits drop w.
def transfer (data : List Nat) : Bool := Id.run do
  let some b := recordFrame data | return false
  let input := Arrays.start 0 [bytes 2,.word 1,.word 87]
  let some (.run moved,w) := walk b.code input 1 | return false
  let some (.stop done (.returned (.word v)),z) := walk b.code input 17 | return false
  let some (.stop miss (.returned (.word 0)),_) :=
    walk b.code (Arrays.start 0 [bytes 2,.word 2,.word 87]) 15 | return false
  return (moved.frame.get (.reg 0) matches some (.buffer (.word 8) 2 _)) &&
    (moved.frame.get (.slot 0)).isNone && unsupported moved w.memory (.bufLen 8 0 (.word 8)) &&
    (done.frame.get (.reg 0)).isNone && (done.frame.get (.slot 3)).isNone &&
    (miss.frame.get (.slot 3)).isNone && unsupported done z.memory (.guard (.bufGet 11 3 10 8) .proved) &&
    decide (v = 87 ∧ word done 2 = some 2)

def transferFailure (data : List Nat) (ix v n : Nat) : Option Exit := do
  let b ← recordFrame data
  let (.stop _ e,_) ← walk b.code (Arrays.start 0 [bytes 2,.word ix,.word v]) n | none
  return e

def invalidTransfer (data : List Nat) : Bool :=
  -- Read the moved source, supply a wide value, then force the taken
  -- branch for i == len. Only the mode distinguishes the last two.
  let forced := data.set 427 2
  (transferFailure (data.set 392 0) 1 87 4 matches some .unsupported) &&
    (transferFailure data 1 256 11 matches some .unsupported) &&
    (transferFailure forced 2 87 11 matches some (.proofGap (some 10))) &&
    (transferFailure (forced.set 520 0) 2 87 11 matches some (.trap 3 (some 10) none))

-- change(mut v: Vec<u8>, ...) first creates and drops a spare empty
-- Vec. loan(mut xs: [u8], ...) exercises the two indexed place rows.
def returned (p : Code) (k : LoanKind) (n : Nat) : Bool := Id.run do
  let some (.run s,w) := walk p (enter k 87) n | return false
  let m := w.memory
  return decide (point s = ⟨9,0,1⟩ ∧ word s 1 = some 87 ∧ word s 3 = some 45 ∧
    m.heap 17 = 17 ∧ m.heap 18 = 87 ∧ m.heap 19 = 19 ∧ m.loans.next = 2) &&
    (m.region 0 2 k).isSome && (m.loans.rights.live 1).isNone && m.callers.isEmpty && s.saved.isEmpty

def change (data : List Nat) : Bool := Id.run do
  let some b := recordFrame data | return false
  let c := enter .buffer 87
  let some (.run s,_) := walk b.code c 5 | return false
  let some (.run t,w) := walk b.code c 6 | return false
  let some (.run u,_) := walk b.code c 7 | return false
  return (s.frame.get (.slot 3) matches some (.buffer (.word 8) 0 _)) &&
    (s.frame.get (.slot 5)).isNone && (s.frame.get (.reg 17)).isNone &&
    (t.frame.get (.slot 3)).isNone && unsupported t w.memory (.bufLen 0 3 (.word 8)) &&
    (u.frame.get (.reg 1) matches some (.bufferRef 0 (.word 8))) &&
    unsupported t w.memory.leave (.bufField 1 0 (.word 8) true) &&
    returned b.code .buffer 20

def loan (data : List Nat) : Bool := Id.run do
  let some p := V31.decode data | return false
  let some (.stop _ .unsupported,w) := walk p.code (enter .sequence 256) 7 | return false
  return returned p.code .sequence 11 && w.memory.heap 18 == 18 &&
    (w.memory.region 0 2 .sequence).isSome && (w.memory.loans.rights.live 1).isNone &&
    w.memory.callers.isEmpty && w.memory.loans.saved.isEmpty

def borrow (data : List Nat) : Bool := Id.run do
  let some b := recordFrame data | return false
  let some (.run s,_) := walk b.code (Arrays.start 0 [records 2]) 19 | return false
  let some (.stop _ (.returned (.word 0)),_) := walk b.code (Arrays.start 0 [records 0]) 18
    | return false
  let matchRow := Datum.buffer (.object namedType) 1
    (fun _ => .record 1 [.text [102,105,114,115,116],.word 73])
  return (s.frame.get (.reg 13) matches some (.record 1 [.text [17],.word 3])) &&
    decide (point s = ⟨0,2,7⟩ ∧ word s 2 = some 2 ∧ word s 11 = some 0 ∧
      Scalars.run b.code (Arrays.start 0 [matchRow]) 29 = some (.word 73))

-- Supply a value only at the expected pure assignment packet.
def assign (p : Code) (c : Config) (r width : Nat) (v : Datum) : Option Config := do
  let (.run s,w) := c | none
  let .assign dst bits := dispatch p (.run s,w) | none
  guard (dst = .reg r ∧ bits = width)
  return Packets.machine.next (i := (.run s,w)) (Packets.Op.assign dst bits) v

-- Track's nested record length is an arbitrary u64. The proved load
-- reads a distinct slice. Widen its subnormal element, then divide by
-- the converted length; only the nested buffer and its length are open.
def track (data : List Nat) : Bool := Id.run do
  let some b := recordFrame data | return false
  let args := [Datum.record 1 [.word 17,.buffer (.word 32) 0 (.word ·)],.slice 32 [5,71],.word 1]
  let some (.run s,w) := walk b.code (Arrays.start 0 args) 6 | return false
  let some cast := tick b.code (.run s,w) | return false
  let some field := assign b.code cast 7 0 (bytes 8) | return false
  let some (.run t,z) := assign b.code field 8 64 (.word 91) | return false
  let some (.run u,q) := walk b.code (.run t,z) 2 | return false
  return decide (point s = ⟨0,2,2⟩ ∧ word s 5 = some 71 ∧ word s 1 = some 2) &&
    decide (point t = ⟨0,2,5⟩ ∧ word t 8 = some 91 ∧ word t 5 = some 71 ∧ word t 1 = some 2) &&
    decide (word t 6 = some 0x3701c00000000000 ∧ word u 9 = some 0x4056c00000000000 ∧
      word u 10 = some 0x3698f78f78f78f79 ∧
      Scalars.run b.code (.run u,q) 4 = some (.word 0x3698f78f78f78f79)) &&
    (t.frame.get (.slot 0) matches some (.record 1 [.word 17,.buffer (.word 32) 0 _])) &&
    (walk b.code (Arrays.start 0 (args.set 1 (.slice 32 [5,2^32]))) 6 matches some (.stop _ .unsupported,_))

def tests : IO Unit := do
  let v ← faultBytes "transfer"
  require "Vec: take, move, checked and inferred bounds, read after write and both drops"
    (transfer v && transfer ((v.set 520 0).set 579 0) && invalidTransfer v)
  require "parameter ownership: sink drop, borrowed writes and deferred inout operations"
    (sinkDrop v && parameterRows)
  require "Vec: empty construction, drop, mutable parameter and caller restoration"
    (change (← faultBytes "change"))
  require "linked mutable slice: scoped write, read, return and failed store"
    (loan (← faultBytes "loan"))
  require "stock record borrow and independent track slice"
    (borrow (← faultBytes "borrow") && track (← faultBytes "track"))
  require "slot identity, malformed buffers, exclusive tickets and refusal after close"
    (siblings && badBuffers && malformed && scopeCases .sequence && scopeCases .buffer && loanErrors)
  IO.println "Checked generic Vec moves, drops, mutable loans, record borrows and scope cleanup"

end Checks.Storage
