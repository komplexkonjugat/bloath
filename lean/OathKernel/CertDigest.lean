import OathKernel.Wire

/- SHA-256 for the OKC1 framing checks. Keep this computation in the
   constructive closure: the library bitwise operations on UInt32 depend
   on choice through Nat.bitwise. Compute intersection by pairs of digits
   instead. The authority proof needs no assumption about digests. -/
namespace OathKernel.Cert

set_option backward.match.sparseCases false

private def nibbles : Array UInt32 :=
  ((List.range 256).map fun n =>
    UInt32.ofNat ((List.range 4).foldl (fun a i =>
      a + 2^i * (n / 2^i % 2) * (n / 2^(4+i) % 2)) 0)).toArray

private def intersect (x y : UInt32) : UInt32 :=
  ([0,4,8,12,16,20,24,28] : List UInt32).foldl (fun a s =>
    let k := ((x >>> s) % 16) + 16 * ((y >>> s) % 16)
    a + ((nibbles.getD k.toNat 0) <<< s)) 0

private def exclusive (x y : UInt32) := x + y - 2 * intersect x y
private def rotate (x n : UInt32) := (x >>> n) + (x <<< (32 - n))
private def sigma (x i j z : UInt32) := exclusive (exclusive (rotate x i) (rotate x j)) z

private def k : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def block (data : Array UInt8) (state : Array UInt32) (index : Nat) : Array UInt32 :=
  let words := (List.range 16).foldl (fun (w : Array UInt32) i =>
    w.push ((List.range 4).foldl (fun v j =>
      256*v + (data.getD (64*index+4*i+j) 0).toUInt32) 0)) #[]
  let schedule := (List.range 48).foldl (fun w i =>
    let x := w.getD (i+1) 0
    let y := w.getD (i+14) 0
    w.push (w.getD i 0 + sigma x 7 18 (x >>> 3) + w.getD (i+9) 0 + sigma y 17 19 (y >>> 10))) words
  let out := (List.range 64).foldl (fun s i =>
    let a := s.getD 0 0
    let b := s.getD 1 0
    let c := s.getD 2 0
    let d := s.getD 3 0
    let e := s.getD 4 0
    let f := s.getD 5 0
    let g := s.getD 6 0
    let h := s.getD 7 0
    let choose := intersect e f + (g - intersect e g)
    let majority := intersect a b + intersect (exclusive a b) c
    let t := h + sigma e 6 11 (rotate e 25) + choose + k.getD i 0 + schedule.getD i 0
    let u := sigma a 2 13 (rotate a 22) + majority
    #[t+u,a,b,c,d+t,e,f,g]) state
  state.zipWith (· + ·) out

def digest (bytes : Bytes) : Bytes :=
  let n := bytes.length
  let data := (bytes ++ [128] ++ List.replicate ((119 - n%64)%64) 0 ++
    (List.range 8).map (fun i => UInt8.ofNat (8*n / 256^(7-i)))).toArray
  let start := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                 0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  let state := (List.range (data.size / 64)).foldl (block data) start
  state.toList.flatMap fun x => ([24,16,8,0] : List UInt32).map fun i => (x >>> i).toUInt8

end OathKernel.Cert
