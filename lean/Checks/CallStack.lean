import Checks.Storage
import Oath.BIR.Generic.Depth
import Oath.BIR.Generic.Summaries

/- Exercise the same dispatch as the linked machine. The only test that
   supplies replies does so after checking the exact request packet. -/
namespace Checks.CallStack
open Oath.BIR.Generic
set_option backward.match.sparseCases false

def param (r slot : Nat) (width := 8) : Binding := ⟨.reg r,[],slot,.leaf (.word width)⟩

-- A recursive call with a different value in slot zero. At its return
-- r0 and the caller's slot must still be distinct.
def recurse (last : Action) : Code :=
  [(⟨7,0,0⟩,{action := .copy (.reg 0) (.slot 0) false}),
   (⟨7,0,1⟩,{action := .branch 0 1 2}),
   (⟨7,1,0⟩,{action := .literal 0 0}),
   (⟨7,1,1⟩,{action := .direct 1 8 7 [param 0 0] [69],origin := some 15}),
   (⟨7,1,2⟩,{action := .ret 1}),
   (⟨7,2,0⟩,{action := .literal 2 37}),
   (⟨7,2,1⟩,{action := last,origin := some 44})]

def recursive : Bool := Id.run do
  let code := recurse (.ret 2)
  let some (.run s,w) := Arrays.drive code 4 (Arrays.start 7 [.word 1]) | return false
  let [c] := s.saved | return false
  let some (.run t,u) := Arrays.drive code 4 (.run s,w) | return false
  return decide (point s = ⟨7,0,0⟩ ∧ c.id = 7 ∧ c.frame.pc = 1 ∧ c.dst = 1 ∧
      w.memory.callers.length = 1 ∧ point t = ⟨7,1,2⟩ ∧ word t 0 = some 0 ∧
      word t 1 = some 37 ∧ Scalars.run code (.run t,u) 1 = some (.word 37)) &&
    (s.frame.get (.slot 0) matches some (.word 0)) && (s.frame.get (.reg 0)).isNone &&
    (t.frame.get (.slot 0) matches some (.word 1)) && (t.frame.get (.reg 2)).isNone &&
    t.saved.isEmpty && u.memory.callers.isEmpty && u.history.isEmpty

theorem recursive_return :
    recursive = true ∧
    ∃ s w, Reachable (recurse (.ret 2)) (Arrays.start 7 [.word 1]) (.stop s (.returned (.word 37)),w) :=
  ⟨by decide +kernel,Scalars.reached (answer := .word 37) (n := 9) (by decide +kernel)⟩

theorem wrong_resume {s t : State} {w u : World} (hit : fetch p (point s) = some i)
    (op : i.action = .ret r) (result : s.frame.get (.reg r) = some v)
    (saved : s.saved = c::rest)
    (wrong : t.id ≠ c.id ∨ t.frame.block ≠ c.frame.block ∨ t.frame.pc ≠ c.frame.pc+1 ∨
      t.frame.get (.reg c.dst) ≠ some v ∨ t.saved ≠ rest ∨
      (∃ x, x ≠ .reg c.dst ∧ t.frame.get x ≠ c.frame.get x) ∨ u ≠ {w with memory := w.memory.leave}) :
    ¬ Step (dispatch p) (.run s,w) (.run t,u) := by
  intro step
  have eq := (return_step hit op result saved w _).mp step
  simp only [Prod.mk.injEq,Control.run.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨id,block,pc,stack,dst,_,other⟩ := resume_frame c rest v
  rcases wrong with h | h | h | h | h | ⟨x,ne,h⟩ | h
  · exact h id
  · exact h block
  · exact h pc
  · exact h dst
  · exact h stack
  · exact h (other x ne)
  · exact h rfl

def interrupts : Bool := Id.run do
  let code := recurse .interrupt
  let some (.run t,u) := Arrays.drive code 8 (Arrays.start 7 [.word 1]) | return false
  let some (.stop _ (.interrupt (some 44)),w) := Arrays.drive code 4 (Arrays.start 7 [.word 0])
    | return false
  let seen := fun (z : World) => z.history matches [.interrupted ⟨7,2,1⟩ (some 44)]
  return seen u && seen w && u.memory.callers.isEmpty && w.memory.callers.isEmpty &&
    t.saved.isEmpty && (t.frame.get (.slot 0) matches some (.word 1)) &&
    decide (point t = ⟨7,1,2⟩ ∧ word t 1 = some 0 ∧ Scalars.run code (.run t,u) 1 = some (.word 0))

-- Swap two inputs into nonconsecutive slots, including one field. A
-- duplicate parameter, wrong kind, missing register or wide word stays open.
def actuals : Bool := Id.run do
  let s := Arrays.sample (.tuple [.word 9,.word 11]) 256 38
  let a := param 1 3
  let b : Binding := ⟨.slot 0,[(.tuple,1)],1,.leaf (.word 8)⟩
  let some args := bindArgs s [a,b] | return false
  let bad := fun bs => execute [] .contract s .empty {action := .direct 5 8 4 bs [69,5,4]}
    matches .request [69,5,4]
  return (args (.slot 1) matches some (.word 11)) && (args (.slot 3) matches some (.word 38)) &&
    (args (.slot 0)).isNone && (args (.reg 1)).isNone && bad [a,{b with slot := 3}] &&
    bad [param 0 1] && bad [param 2 1] && bad [{b with path := []}] &&
    bad [{a with type := .slice 8 none}] && bad [{b with type := .leaf .text}]

theorem stack_controls : interrupts = true ∧ actuals = true := by decide +kernel

def indirect := [0,1,10,72,11,1,1,0,10,0]
def foreign := [0,1,10,73,11,0,1,99,0,0,0,0,0,0,0,0,0]

def requestCode : Code := [(point Storage.parent,{action := .effect foreign})]
def initial : World := {memory := Storage.memory .sequence,mode := .contract}
def answer (r : Reply) : Config :=
  Packets.machine.next (i := (.run Storage.parent,initial)) (Packets.Op.request foreign) r

theorem replies (j : Config) :
    Step (dispatch requestCode) (.run Storage.parent,initial) j ↔ ∃ r, answer r = j := by
  exact (open_call (p := requestCode) (s := Storage.parent) (i := {action := .effect foreign})
    (bytes := foreign) rfl (.inl rfl) initial).2 j

def replyCases : Bool := Id.run do
  let make := fun t => Reply.mk t (fun _ => 99) [53] []
  let (.run waiting,w) := answer (make .wait) | return false
  let (.run resumed,u) := answer (make (.resume Scalars.empty)) | return false
  let (.stop _ (.trap 7 (some 42) none),z) := answer (make (.exit (.trap 7 (some 42)))) | return false
  let invoke := {Storage.call 61 with events := [53]}
  let (.run child,v) := answer invoke | return false
  let [caller] := child.saved | return false
  let invalid := {invoke with permissions := invoke.permissions ++ [.close 0],heap := fun _ => 99}
  let (.stop _ .unsupported,bad) := answer invalid | return false
  let logged := fun (a : World) => match a.history with
    | [.interaction k bytes [53]] => decide (k = point Storage.parent ∧ bytes = foreign)
    | _ => false
  return [w,u,z,v,bad].all logged && decide (point waiting = point Storage.parent ∧
      w.memory.heap 18 = 99 ∧ point resumed = ⟨9,0,1⟩ ∧ word resumed 3 = none ∧
      u.memory.heap 18 = 99 ∧ z.memory.heap 18 = 99 ∧ caller.id = 9 ∧ caller.dst = 1 ∧
      point child = ⟨0,0,0⟩ ∧ v.memory.callers.length = 1 ∧ bad.memory.heap 18 = 18) &&
    (child.frame.get (.slot 2) matches some (.word 61)) &&
    (v.memory.region 1 0 .sequence).isSome && (v.memory.region 0 2 .sequence).isNone &&
    bad.memory.callers.isEmpty && (bad.memory.region 0 2 .sequence).isSome

theorem open_replies :
    Multisite.row (indirect ++ [0,0]) = some (.effect indirect,[]) ∧
    Multisite.row (foreign ++ [0,0]) = some (.effect foreign,[]) ∧ replyCases = true := by
  repeat' apply And.intro
  all_goals decide +kernel

-- Stock v33 demo.nested(x) requires 0 ≤ x ≤ 100 and returns middle(x);
-- middle calls leaf, which returns its i64 parameter. Both are guard-free.
def outer := [0,1,10,69,11,1,1,0,10,0]
def inner := [0,1,0,69,1,2,1,0,0,0]
def site : Site := ⟨0,7,2⟩
def middle : Site := ⟨1,0,1⟩

def entryCall : Instruction := ⟨.direct 11 64 1 [param 10 0 64] outer,some 10,0,722,732,[]⟩
def middleRead : Instruction := ⟨.copy (.reg 0) (.slot 0) false,some 1,1,1086,1098,[]⟩
def innerCall : Instruction := ⟨.direct 1 64 2 [param 0 0 64] inner,some 0,1,1100,1110,[]⟩
def middleRet : Instruction := ⟨.ret 1,some 0,1,1112,1116,[]⟩
def leafRead : Instruction := ⟨.copy (.reg 0) (.slot 0) false,some 0,2,1211,1223,[]⟩
def leafRet : Instruction := ⟨.ret 0,some 0,2,1225,1229,[]⟩

def helpers (m : V31.Module) : Bool :=
  let p := m.image.code
  let mid : Code := [(⟨1,0,0⟩,middleRead),(middle,innerCall),(⟨1,0,2⟩,middleRet)]
  let leaf : Code := [(⟨2,0,0⟩,leafRead),(⟨2,0,1⟩,leafRet)]
  decide (m.eligible.map (fun b => (b.id,b.code)) = [(1,mid),(2,leaf)] ∧
    V31.closeCalls m.eligible 1 = [(2,1)] ∧
    V31.closeCalls m.eligible m.eligible.length = [(1,1),(2,1)] ∧
    fetch p site = some entryCall ∧ fetch p ⟨1,0,0⟩ = some middleRead ∧
    fetch p middle = some innerCall ∧ fetch p ⟨1,0,2⟩ = some middleRet ∧
    fetch p ⟨2,0,0⟩ = some leafRead ∧ fetch p ⟨2,0,1⟩ = some leafRet)

-- Instantiate the summary theorem on the two actual linked bodies. The
-- world, suspended stack and all other caller registers are arbitrary.
theorem helper_return {m : V31.Module} {s : State} (link : helpers m)
    (atCall : point s = site) (actual : s.frame.get (.reg 10) = some (.word x))
    (small : x < 2^64) (w : World) :
    Reachable m.image.code (.run s,w) (.run (write s 11 x),w) ∧
      Step (dispatch m.summaryCode) (.run s,w) (.run (write s 11 x),w) := by
  obtain ⟨bodies,first,known,hit,read,call,ret,load,last⟩ := of_decide_eq_true link
  let args : Values := fun i => if i = .slot 0 then some (.word x) else none
  let typed : Values → Prop := fun a => a (.slot 0) = some (.word x)
  have valid : Input.accepts (.leaf (.word 64)) (.word x) := decide_eq_true small
  have bind {a : State} {r : Nat} (live : a.frame.get (.reg r) = some (.word x)) :
      bindArgs a [param r 0 64] = some args := by
    simp [args,bindArgs,param,projectField,Datum.readPath,guard,live,valid]
    rfl
  rw [← atCall] at hit
  obtain ⟨b,hb,mid,_,compare⟩ := V31.closed_return (typed := typed) (dst := 11) (width := 64)
    (g := 1) (bytes := outer) hit rfl (bind actual) rfl (by rw [known]; rfl) w
  obtain ⟨f,hf,leaf,verified⟩ := V31.verified_layer (bodies := m.eligible) (fuel := 0)
    (g := 2) (n := 1) (by rw [first]; exact .head _) typed
  have midRows := List.mem_map_of_mem (f := fun a : V31.Body => (a.id,a.code)) hb
  have leafRows := List.mem_map_of_mem (f := fun a : V31.Body => (a.id,a.code)) hf
  simp [bodies,mid,leaf] at midRows leafRows
  let a := enter s 11 1 args
  let u := {w with memory := w.memory.enter}
  let t := write a 0 x
  let child := enter t 1 2 args
  let z := {u with memory := u.memory.enter}
  have start : V31.Concrete m.image.code b args a.saved w a u := by
    have h := V31.Concrete.start (p := m.image.code) (b := b) (args := args) (saved := a.saved) (w := w)
    rw [mid] at h; exact h
  have sent : V31.Concrete m.image.code b args a.saved w t u :=
    .localStep start (by rw [midRows]; rfl) read rfl ⟨.word x,rfl⟩
      ((tick_iff (s := a) read u rfl).mpr rfl)
  have entered : V31.Concrete m.image.code f args child.saved u child z := by
    have h := V31.Concrete.start (p := m.image.code) (b := f) (args := args) (saved := child.saved) (w := u)
    rw [leaf] at h; exact h
  have loaded : V31.Concrete m.image.code f args child.saved u (write child 0 x) z :=
    .localStep entered (by rw [leafRows]; rfl) load rfl ⟨.word x,rfl⟩
      ((tick_iff (s := child) load z rfl).mpr rfl)
  have fits : Packets.result 64 (.word x) = .word x := V31.result_typed valid
  have run : V31.Concrete m.image.code b args a.saved w (write t 1 x) u :=
    .call (dst := 1) (width := 64) (bytes := inner) (r := 0) sent (by rw [midRows]; rfl) call
      (by rw [leaf]; rfl) (bind (a := t) (r := 0) rfl) verified rfl loaded
      (by rw [leafRows]; rfl) last rfl rfl fits ((tick_iff (s := write child 0 x) last z rfl).mpr rfl)
  obtain ⟨path,step,_⟩ := compare _ _ _ 1 _ run (by rw [midRows]; rfl) ret rfl rfl fits
  exact ⟨path,step⟩

def nested (bytes : List Nat) : Bool := Id.run do
  let some m := V31.decodeModule bytes | return false
  let p := m.image.code
  let some (.run s,w) := Arrays.drive p 18 (Arrays.start m.entry [.word 37]) | return false
  let [c,d] := s.saved | return false
  let some (.run t,u) := Arrays.drive p 3 (.run s,w) | return false
  let action := fun q k => (fetch q k).map Instruction.action
  return helpers m && decide (action m.summaryCode site = some (.pureOpaque 11 64) ∧
    action m.summaryCode middle = some (.pureOpaque 1 64) ∧
    point s = ⟨2,0,0⟩ ∧ c.id = 1 ∧ c.dst = 1 ∧ c.frame.pc = 1 ∧ d.id = 0 ∧ d.dst = 11 ∧
    d.frame.block = 7 ∧ d.frame.pc = 2 ∧ w.memory.callers.length = 2 ∧
    point t = ⟨0,7,3⟩ ∧ word t 11 = some 37 ∧ word t 10 = some 37) &&
    (s.frame.get (.slot 0) matches some (.word 37)) && (s.frame.get (.reg 0)).isNone &&
    (s.frame.get (.slot 1)).isNone && t.saved.isEmpty && u.memory.callers.isEmpty && u.history.isEmpty

-- Replace just the instruction and adjust the containing frame's size.
def replaceCall (b payload : List Nat) :=
  (b.take 722 ++ payload ++ b.drop 732).set 197 (169 + payload.length)

def isRequest (b payload : List Nat) : Bool := Id.run do
  let some m := V31.decodeModule b | return false
  let p := m.image.code
  let some (.run s,w) := Arrays.drive p 15 (Arrays.start m.entry [.word 37]) | return false
  let .request bytes := (dispatch p (.run s,w) : Packets.Op (.run s)) | return false
  return decide (point s = site ∧ bytes = payload ∧
    (fetch m.summaryCode site).map Instruction.action = some (.effect payload)) &&
    (Arrays.drive p 1 (.run s,w)).isNone

def mismatches (b : List Nat) : Bool :=
  -- Indirect, C, short and long arity, argument and destination types,
  -- inout and sink conventions, then the callee's convention, slot and return.
  [indirect,foreign,(outer.take 6 ++ [0]),outer.set 6 2 ++ [0,10,0],
    outer.set 8 8,outer.set 4 9,outer.set 9 1,outer.set 9 2].all
      (fun payload => isRequest (replaceCall b payload) payload) &&
    [b.set 1060 1,b.set 1072 4,b.set 1079 0].all (fun change => isRequest change outer) &&
    (V31.decode (b.set 727 3)).isNone

-- Replace the leaf return by a trap at a distinct origin. Its result
-- ValueUse disappears from BirFrames, shortening the frame by two.
def leafTrap (b : List Nat) (kind : Nat) :=
  (b.take 1225 ++ [4,kind,1,42] ++ (b.drop 1229).take 25 ++ b.drop 1256).set 1151 105

def refused (b : List Nat) : Bool := Id.run do
  let some m := V31.decodeModule b | return false
  return (V31.closeCalls m.eligible m.eligible.length).isEmpty &&
    ((fetch m.summaryCode site).map Instruction.action matches some (.direct ..))

def noSummary (b : List Nat) : Bool :=
  -- Self-call, trapping leaf and indirect call in the middle frame.
  refused (b.set 1105 1) && refused (leafTrap b 4) && refused ((b.set 1103 72).set 1105 0)

def blame (b : List Nat) : Bool :=
  let failed := b.set 396 5 -- pass r5 twice, violating the leaf's strict inequality
  let args := [Datum.slice 32 [2,3,4]]
  decide (Arrays.linked failed args 16 = some (.trap 4 (some 6) (some 0)) ∧
    Arrays.linked (failed.set 755 5) args 16 = some (.trap 5 (some 0)))

def tests (load : String → IO (List Nat)) : IO Unit := do
  let b ← load "nested"
  require "stack, interrupt and external reply frames" (recursive && actuals && interrupts && replyCases)
  require "nested calls and guard-free summaries"
    (nested b && decide (Arrays.linked b [.word 37] 32 = some (.word 37) ∧
      Scalars.linked b [101] 15 = some .denied ∧ Scalars.linked b [101] 15 .frozen = some (.trap 4 (some 0))))
  require "open wire requests and refused summaries" (mismatches b && noSummary b)
  require "requires uses the immediate caller and other traps retain the leaf origin"
    (blame (← load "views/call") && decide (
      Arrays.linked (leafTrap b 4) [.word 37] 20 = some (.trap 4 (some 0) (some 1)) ∧
      Arrays.linked (leafTrap b 5) [.word 37] 20 = some (.trap 5 (some 42))))
  IO.println "Checked generic recursive returns, verified helpers, traps, interrupts and open calls"

end Checks.CallStack
