import Oath.Wasm.Wrappers.Sound
import Checks.WasmLinear

namespace Checks.Wasm.Wrappers
open Oath.Wasm Oath.Wasm.Structural Oath.Wasm.Structural.Wrappers
set_option backward.match.sparseCases false

-- This framed body contains a block, outside the structural encoder's
-- vocabulary. Its original function index stays zero in every test.
def sibling : Sibling :=
  ⟨some [115],signatureOf 0,[8,0,2,0x40,1,11,0x42,42,11]⟩

def spec : EntrySpec := ⟨7,[101],[]⟩

def guarded : Oath.Wasm.Structural.Linear.Image :=
  let rows := Structural.rows 7 0 [.literal 0 0,.branch 0 1 2] ++
    Structural.rows 7 1 [.literal 0 42,.ret 0] ++
    [(⟨7,2,0⟩,{action := .trap 4,origin := some 9})]
  ⟨⟨7,[⟨7,0,0,1⟩],rows⟩,⟨1,16⟩,[]⟩

def sample := Oath.Wasm.Structural.Wrappers.emit guarded [spec] [sibling]

def result : Bool :=
  sample.any fun bs =>
    (start bs spec.symbol [] >>= run 200).any fun t =>
      t.trapOK 0 ⟨4,9,7⟩ && (t.reuse [115] []).isNone

-- Each mutation must still validate. Require independent failure of
-- both the static binding in the decoded module and exact byte binding.
def refused (old new : Bytes) :=
  sample.any fun bs =>
    (Linear.edit old new bs).any fun changed =>
      (validate changed).any fun m =>
        !linkedOK guarded (table guarded 1 [spec]) m &&
        !Oath.Wasm.Structural.Wrappers.check guarded [spec] [sibling] changed

def bypass := refused [0x42,0,0x21,0,1] [0x42,1,0x21,0,1]
def recordEdit (k o f : Nat) :=
  refused [0x42,5,0x42,9,0x42,7,0x10,1] [0x42,k,0x42,o,0x42,f,0x10,1]
def shifted := refused [1,101,0,2] [1,101,0,0]
def displaced := refused [0x41,8,0x20,2,0xa7,0x36,2,0] [0x41,16,0x20,2,0xa7,0x36,2,0]
def handlerEdit := refused [0x41,12,0x41,0,0x36] [0x41,12,0x41,1,0x36]
def poisonEdit := refused [0x42,0,0x24,0] [0x42,1,0x24,0]

theorem exact_denial : result = true := by decide +kernel

end Checks.Wasm.Wrappers
