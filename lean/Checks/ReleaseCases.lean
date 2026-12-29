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
    [5,117,155,241,188,66,236,125,174,164,21,109,248,78,213,231,
     173,12,167,134,188,196,18,51,67,172,13,131,15,252,98,101],
    [55,18,116,142,250,150,183,224,31,18,147,127,177,79,69,0,
     134,211,197,1,31,61,92,73,134,67,234,102,165,238,96,123]⟩
  | .linux => ⟨.linux,
    [139,247,153,135,136,229,86,106,163,66,16,122,223,174,230,0,
     9,99,211,86,92,6,226,203,250,201,108,121,167,127,29,196],
    [57,104,139,73,123,206,200,90,227,239,185,81,199,146,239,16,
     43,249,171,246,3,252,168,20,30,231,4,1,53,121,68,126]⟩

def whole (t : Platform) : Domain := ⟨t,fun _ _ => true⟩

-- Insert a well-formed, unreferenced u8 constant into the empty pool.
def withPool (src : Bytes) (atByte value : Nat) :=
  src.take atByte ++ [1,2,0,value] ++ src.drop (atByte+1)

end Checks.ReleaseCases
