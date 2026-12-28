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
    (src.drop 62).take 96 ++ [176,1] ++ (src.drop 160).take 140 ++ [1,4] ++ symbol ++ src.drop 301

def images (src dst : Bytes) (t : Platform) := (library t src,library t dst)

def pins : Platform → Receipt
  | .web => ⟨.web,
    [126,223,53,106,33,57,245,36,99,253,151,221,215,76,28,248,
     3,225,245,69,219,205,9,34,121,59,32,205,29,191,232,131],
    [125,179,30,150,75,12,253,23,65,253,147,234,150,169,122,171,
     69,206,139,165,148,185,7,65,232,58,210,241,162,123,238,26]⟩
  | .linux => ⟨.linux,
    [97,178,148,7,245,36,45,159,233,136,117,229,161,212,200,12,
     121,8,58,65,245,138,38,159,126,193,252,175,230,93,17,24],
    [252,105,215,90,211,196,177,76,99,228,158,213,40,167,19,237,
     195,46,31,159,188,4,173,31,54,85,81,201,18,62,180,233]⟩

def whole (t : Platform) : Domain := ⟨t,fun _ _ => true⟩

-- Insert a well-formed, unreferenced u8 constant into the empty pool.
def withPool (src : Bytes) (atByte value : Nat) :=
  src.take atByte ++ [1,2,0,value] ++ src.drop (atByte+1)

end Checks.ReleaseCases
