import Checks.X64Structural
import Oath.X64.StorageCert

namespace Checks.X64Storage
open Oath.X64 Oath.X64.Structural.Storage
open Oath.X64.Structural (Text Proc)
open Oath.BIR.Opt.Release (Arg lowWord)
open Checks.X64Structural (base sp tls block)
set_option backward.match.sparseCases false

def host (t : Text) (args : List Arg) : Host :=
  let h := X64Structural.host t (args.flatMap raw)
  let mem := args.foldl (fun m arg => match arg with
    | .word _ => m
    | .view a xs => m.install a (xs.flatMap fun x => Codec.emit x 4).toArray true false false)
    h.start.core.mem
  ⟨tls,{h.start with core := {h.start.core with mem}},args⟩

def limits :=
  descriptorOK 0 0 none 0 0 && descriptorOK 1 (2^48-1) none 1 (2^48-1) &&
  descriptorOK 4 (2^32) none 4 (2^32) && lowWord (2^32) == 0 &&
  lowWord (2^32+7) == 7 && descriptorOK (2^64-5) 1 (some 1) (2^64-5) 1

theorem long_view : limits = true := by decide +kernel

def invalid :=
  !descriptorOK 1 (2^48) none 1 (2^48) && !descriptorOK 0 1 none 0 1 &&
  !descriptorOK (2^64-4) 1 none (2^64-4) 1 &&
  !descriptorOK (2^64-3) 1 none (2^64-3) 1 && !descriptorOK 7 1 (some 2) 7 1

-- A zero low word cannot stand for an empty slice in the argument
-- register file. A low count near the address limit also hides carry.
def truncated :=
  let regs := (Regs.zero.write GP.rdi 64 4).write GP.rsi 64 (2^32)
  let m : Machine := {core := {pc := base,regs,mem := .empty}}
  !inputs m 0 [(0,.view none)] [.view 4 []] &&
    !descriptorOK (2^64-8) (2^32+1) none (2^64-8) 1 &&
    !descriptorOK 4 (2^48+1) none 4 1

def overlap :=
  let frame : Area := ⟨sp-8328,8336⟩
  let code : Area := ⟨base,651⟩
  let ok := fun a => regions frame tls.block code [.view a [7]]
  ok (frame.base-4) && !ok (frame.base-3) && !ok sp && !ok (tls.block.base+tls.code) &&
    !ok (base-2) && !regions frame ⟨sp-1,4⟩ code [] && !regions frame tls.block frame [] &&
    !regions frame code code []

def missingPage :=
  let m : ByteMap := ⟨fun p => if sp-8192 ≤ p && p < sp-4096 then none
    else some ⟨0,true,true,false⟩⟩
  let start : Machine := {core := {pc := base,regs := Regs.zero.write GP.rsp 64 sp,mem := m}}
  let frame : Frame := ⟨[],8328⟩
  (Probe.loop m sp 1).isSome && (Probe.loop m sp 2).isNone && (frame.prologue start).isNone

-- Two distinct 32-bit elements. The store replaces only the second
-- one. Index scaling and store width both affect the observable result.
def pair : Structural.Storage.Plan :=
  let f : Proc := ⟨0,[],[65],[64,32,65,32,65,65],32⟩
  let l : Structural.Storage.Layout := ⟨f,[],[
    (.slot 0,⟨40,.owned 32 2⟩),(.reg 0,⟨8,.word 64⟩),(.reg 1,⟨16,.word 32⟩),
    (.reg 2,⟨48,.owned 32 2⟩),(.reg 3,⟨32,.word 32⟩)]⟩
  let a : Oath.BIR.Generic.Shape := ⟨32,.owned 2⟩
  let code := block 0 0 [.literal 0 1,.literal 1 11,.fill 2 2 1 32,.copy (.slot 0) (.reg 2) false,
    .literal 1 65537,.guard (.store 0 0 1 a) .checked,.guard (.load 3 0 0 a) .proved,.ret 3]
  ⟨⟨0,[f],code⟩,[],[l],⟨0,[],[]⟩⟩

def mutation (store : Bool) (atByte : Nat) (value : UInt8) (execute : Bool) :=
  (emit base pair).any fun t =>
    let expected := Fields.codec.write (access store 4 4 1 40)
    (t.lines.find? fun l => decide (encode l.inst = expected)).any fun l =>
      let bs := t.listing.bytes.set (l.pc-base+atByte) value
      (decodeStream base bs).any fun lines =>
        let changed := {t with listing := {t.listing with bytes := bs},lines}
        !matchesCode base pair bs && (!execute || (verify base pair changed (host changed []) 80 80).isNone)

-- All mutations remain decodable. SIB scale 2, an 8-bit store, and
-- selecting the neighbouring element each violate the original row.
def wrongStride := mutation false 2 0x4c false
def wrongWidth :=
  let op := indexed ⟨0,0,0⟩ .checked false ⟨40,.owned 32 2⟩ ⟨8,.word 64⟩ ⟨32,.word 16⟩
  (op ⟨16,.owned 2⟩).isNone && (op ⟨32,.owned 2⟩).isNone &&
    mutation true 0 0x88 false

def displacement := mutation false 3 36 false && mutation true 3 36 false

theorem element_layout :
    (Format.owned 8 4097).size = 4104 ∧
    (Format.owned 32 2).size = 8 ∧ fits pair.program (pair.layouts.headD ⟨⟨0,[],[],[],0⟩,[],[]⟩) = true ∧
    indexGuard ⟨0,0,0⟩ .proved (Structural.mov 0 2) = [] := by decide +kernel

def badProof :=
  let action := Oath.BIR.Generic.Action.guard
    (.load 1 0 0 ⟨32,.slice none⟩) Oath.BIR.Bounds.proved
  let p : Structural.Program := ⟨0,[],block 0 0 [action]⟩
  let get : Oath.BIR.Generic.Values := fun
    | .slot 0 => some (.slice 32 [7])
    | .reg 0 => some (.word 1)
    | _ => none
  let i : Oath.BIR.Generic.Config := (.run ⟨0,⟨0,0,get⟩,[]⟩,{memory := .empty})
  (Structural.sourceStep p i).any (fun j => j.1 matches .stop _ (.proofGap _)) &&
    (dispatched p i).isNone

end Checks.X64Storage
