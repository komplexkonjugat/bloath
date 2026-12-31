import OathKernel.RouteProof

/- A list in topological order, with arbitrary sharing. A vertex may
   use its own prefix of the common dictionary and its own grant list.
   The proof budget counts each vertex once, also for unused vertices. -/
namespace OathKernel

set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000

inductive ProofGraph (t : Table) (g : Grants) : List Exported → Nat → Prop where
  | empty : ProofGraph t g [] 0
  | step {prev : List Exported} {n a b s z k : Nat} {u : Table} {h : Grants}
      {pin cert : Bytes} {ds : List Row} {f : ImportMap} :
      ProofGraph t g prev n →
      Accepted pin cert (goal u h a b s) z k →
      readNodes u ds = some (t,[]) → Wired u g h prev f →
      ProofGraph t g (⟨s,a,b,transferred f z⟩ :: prev) (n+payloadCost f pin cert)

def Replayed (t : Table) (g : Grants) (prev : List Exported) (n : Nat) :=
  ∃ ps rs v o, Small ps ∧ Small rs ∧ readNodes t ps = some (v,[]) ∧
    rs.foldlM (submit v g) {} = some o ∧ PresentsExports o prev ∧ ps.length+rs.length = n

variable {f : ImportMap} {m : Maps} {a b k i j w z n s : Nat} {r : Row}
    {t u v : Table} {h g : Grants} {p q : Fact} {o c d start : Book} {prev : List Exported}
    {ps rs ds : List Row} {pin cert : Bytes} {ω : Relations} {den : Den}

theorem Replayed.step (before : Replayed t g prev n)
    (given : Accepted pin cert (goal u h a b s) z k)
    (extra : readNodes u ds = some (t,[])) (links : Wired u g h prev f)
    (bound : g.size ≤ 64) (fit : t.size+(n+payloadCost f pin cert) ≤ cap) :
    Replayed t g (⟨s,a,b,transferred f z⟩ :: prev) (n+payloadCost f pin cert) := by
  obtain ⟨ps,rs,v,o,sp,sr,rd,log,seen,rfl⟩ := before
  obtain ⟨xs,ys,x,y,j,sx,sy,re,run,has,cost,_⟩ := given.payload f
  rw [cost,Nat.add_add_add_comm ps.length rs.length] at fit ⊢
  obtain ⟨scope,total⟩ := request_good given.subject
  obtain ⟨_,base⟩ := total (fun _ _ => False)
  change Model _ u _ at base
  obtain ⟨_,mt,_⟩ := read_extends base extra
  obtain ⟨_,mv,_⟩ := read_extends mt rd
  obtain ⟨_,mx,_⟩ := read_extends base re
  let addr := IndexMap.shift u.size (ds.length+ps.length)
  let maps := Maps.offset addr {}
  have ren : Renames maps.node u v := unchanged base
    (Nat.le_trans (node_mono extra) (node_mono rd))
    (fun _ lt => keep_cell (append_read extra rd) lt) (fun _ lt => IndexMap.before lt)
  have nodes : v.size+xs.length ≤ cap := by
    rw [read_size rd,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) fit
  have offset : u.size+(ds.length+ps.length) = v.size := by
    rw [read_size rd,read_size extra,Nat.add_assoc]
  obtain ⟨qs,w,reloc,more,names⟩ := move_nodes (m := maps) ren (Nat.le_refl _)
    rfl offset (Nat.le_succ_of_le nodes) re
  obtain ⟨_,mw,_⟩ := read_extends mv more
  have room : rs.length+bill f ys ≤ 65536 :=
    Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_left ..) fit))
  obtain ⟨init,log',same⟩ := extend_block mv (node_mono more) (fun _ lt => keep_cell more lt)
    (Nat.le_trans (Nat.le_add_right ..) room) log
  have old : PresentsExports init prev := by
    intro p hp
    obtain ⟨l,e⟩ := seen p hp
    exact ⟨l,same e⟩
  let M := Maps.offset addr init
  have route : Routing u x w M f g h prev := by
    refine ⟨names,mx.ordered,?_,?_,?_,links,scope.size,bound,?_⟩
    · exact fun _ lt => IndexMap.before lt
    · intro i hi
      rw [hd,keep_cell (append_read extra (append_read rd more)) (head_lt hi (by intro; contradiction))]
      exact hi
    · exact fun p hp => IndexMap.before (formula_lt (scope.valid p hp).1)
    rw [read_size more,reloc.length]
    exact nodes
  have room' : init.size+bill f ys ≤ 65536 := by
    rw [book_count log',show Book.size {} = 0 from rfl,Nat.zero_add]
    exact room
  obtain ⟨zs,book,sz,len,replay,routed⟩ := route_block route (offset_aligned addr init)
    (RoutedProof.beginAt x M f old) room' sy run
  have full : (rs++zs).foldlM (submit w g) {} = some book := by
    rw [checked_prefix,log']; exact replay
  obtain ⟨_,j',y',hit',tr⟩ := routed.facts has
  have size := ((block_sound mw bound (empty_sound _ _) full).ledger.get hit').size
  have mask : y' = transferred f z :=
    translates.unique tr (transferred_exact f z) size (bits_lt ..)
  have first : M.node.atIndex a = a := IndexMap.before (formula_lt scope.domain)
  have last : M.node.atIndex b = b := IndexMap.before (formula_lt scope.observation)
  simp only [retag,mask,first,last] at hit'
  refine ⟨ps++qs,rs++zs,w,book,Small.both.mpr ⟨sp,reloc.short sx⟩,Small.both.mpr ⟨sr,sz⟩,
    append_read rd more,full,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨j',hit'⟩
    exact routed.old p hp
  rw [List.length_append,List.length_append,reloc.length,len]

theorem ProofGraph.replay (net : ProofGraph t g prev n) (bound : g.size ≤ 64)
    (fit : t.size+n ≤ cap) : Replayed t g prev n := by
  induction net with
  | empty => exact ⟨[],[],t,{},by simp [Small],by simp [Small],rfl,rfl,by simp [PresentsExports],rfl⟩
  | step _ given extra links ih =>
    exact (ih (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _) fit)).step
      given extra links bound fit

theorem graph_bytes (net : ProofGraph t g prev n) (out : ⟨s,a,b,z⟩ ∈ prev)
    (req : request pin = some (goal u g a b s)) (small : Small ds)
    (read : readNodes u ds = some (t,[]))
    (fit : (goal u g a b s).rows+(ds.length+n+1) ≤ cap) :
    ∃ cert, Accepted pin cert (goal u g a b s) z (ds.length+n) ∧
      cert.length = 4+pin.length+13*(ds.length+n+1) := by
  have enough : t.size+n ≤ cap := by
    rw [read_size read,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_succ_of_le (Nat.le_add_right ..)) (Nat.le_succ _)) fit
  obtain ⟨ps,rs,v,o,sp,sr,re,log,seen,len⟩ := net.replay (request_good req).1.size enough
  obtain ⟨j,has⟩ := seen _ out
  have proof : Derives t g a b z n := ⟨ps,rs,v,o,j,sp,sr,re,log,has,len⟩
  obtain ⟨cert,h⟩ := (proof.contract small read).pack req fit
  exact ⟨cert,h,h.bytes⟩

end OathKernel
