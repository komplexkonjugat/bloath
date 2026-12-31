import Oath.BIR.Generic.ReleaseLink

/- Fixed links of the two-frame helper fixture. The kernel checks the
   complete links and offsets. The compiled suite measures these same
   byte strings with the file consumer's SHA-256 implementation. -/
namespace Checks.ReleaseCases
open Oath.BIR.Opt.Release
set_option backward.match.sparseCases false

def demo := [100,101,109,111]
def owner : Export := ⟨0,demo,[(0,.word 8)]⟩

def roster : Roster :=
  ⟨[0,1],[(0,[111,97,116,104,95,105,110,112,117,116,58,100,101,109,111,46,104,101,108,112,101,114]),
          (1,[111,97,116,104,95,105,110,112,117,116,58,100,101,109,111,46,98,117,109,112])],
    [(⟨0,0,1⟩,1)],[owner]⟩

-- Only the platform, string table, first frame length and export field
-- change. Each edit therefore acquires its own displacement.
def library (arch : Platform) (src : Bytes) (symbol := demo) :=
  let t := arch.name.length :: arch.name
  src.take 5 ++ t ++ [2,0,0,0,0,0,2,4] ++ symbol ++ t ++
    (src.drop 62).take 96 ++ [177,1] ++ (src.drop 160).take 140 ++ [1,4] ++ symbol ++ src.drop 301

def images (src dst : Bytes) (t : Platform) := (library t src,library t dst)

def pins : Platform → Receipt
  | .web => ⟨.web,
    [218,185,171,141,230,100,194,246,76,150,81,180,136,231,37,124,
     68,211,73,74,119,111,135,96,178,203,142,198,53,206,255,161],
    [60,4,187,215,34,29,147,109,69,128,189,231,226,165,68,209,
     231,63,214,130,98,159,214,2,159,104,180,70,207,186,158,205]⟩
  | .linux => ⟨.linux,
    [82,107,32,81,133,42,127,33,186,130,200,161,141,181,149,202,
     204,138,161,69,129,223,89,184,50,179,5,221,190,70,29,235],
    [92,106,216,203,157,247,26,15,95,85,33,109,200,73,166,69,
     55,204,233,183,99,153,39,100,105,96,125,2,219,18,86,226]⟩

def whole (t : Platform) : Domain := ⟨t,fun _ _ => true⟩

-- Insert a well-formed, unreferenced u8 constant into the empty pool.
def withPool (src : Bytes) (atByte value : Nat) :=
  src.take atByte ++ [1,2,0,value] ++ src.drop (atByte+1)

end Checks.ReleaseCases
