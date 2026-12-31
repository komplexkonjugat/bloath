import Oath.Source.Layout

namespace Oath.Source
set_option backward.match.sparseCases false

deriving instance DecidableEq for Binder

structure Input where
  name : Bytes
  mode : Binder
  ty : Idx
  deriving DecidableEq

structure Signature where
  symbol : Symbol
  arguments : List Idx
  inputs : List Input
  result : Idx
  constant : Bool
  deriving DecidableEq

abbrev Subst := List (Bytes × Idx)

inductive RootKind where
  | ordinary | main | exported

structure Scope where
  origin : Origin
  subst : Subst
  root : RootKind := .ordinary

-- All admitted exports are needs-free. A local export can call a
-- sibling export, but only an FFI-authorized one can call main.
def Scope.localExport (s : Scope) : Bool :=
  (s.root matches .exported) && !s.origin.authority.isExternal

def Scope.primaryRoot (s : Scope) : Bool :=
  match s.root with
  | .main => s.origin.authority.isRoot
  | .exported => s.localExport && s.origin.authority.allowFfi
  | .ordinary => false

structure Job where
  loc : Located
  scope : Scope
  sig : Signature

-- Each scope allocates fresh slot numbers, even for shadowed names.
structure Local where
  name : Bytes
  slot : Nat
  ty : Idx
  writable : Bool
  owner : Bool
  live : Bool := true
  -- Only a view parameter's referent is known to outlive the whole call.
  viewParam : Bool := false
  deriving DecidableEq

abbrev Locals := List Local

inductive Step where
  | bind (x : Local)
  | load (x : Local)
  | take (x : Local)
  | store (x : Local)
  | cleanup (scope : Locals) (dropSlots : List Nat)
  | field (parent field : Nat)
  | arm (parent arm : Nat)
  | call (sig : Signature)
  | typed (ty : Idx)
  | contract (pre : Bool)
  | assertion
  | fork | alternative | join | loopHead | backEdge
  | leave
  deriving DecidableEq

structure Context where
  target : Target
  types : Types := []
  jobs : List Job := []
  locals : Locals := []
  loans : List (Nat × Bool) := []
  nextSlot : Nat := 0
  steps : List Step := []
  stopped : Bool := false
  pureOnly : Bool := false
  budget : Nat := 65536

abbrev Check := StateT Context (OptionT Demand)

def ask (q : Query) : Check Located := fun s =>
  Demand.read q fun d => .done (some (d,s))

def need (o : Option α) : Check α := do
  let some x := o | failure
  return x

def spend : Check Unit := do
  let s ← get
  guard (s.budget > 0)
  set {s with budget := s.budget-1}

def emit (a : Step) : Check Unit := modify fun s => {s with steps := a::s.steps}
def cell (i : Idx) : Check Cell := do need (byIndex (← get).types i)
def form (i : Idx) : Check Form := do return (← cell i).form

-- Visit each interned type at most once per query. Recursing through
-- shared generic arguments would expand a small DAG into a large tree.
private def property (ts : Types) (i : Idx) (test : (Idx → Bool) → Form → Bool) : Bool :=
  let facts := (ts.take (i+1)).foldl (fun known c =>
    known ++ [test (fun j => (byIndex known j).getD true) c.form]) []
  (byIndex facts i).getD true

-- This fragment has no return-origin annotations. Borrowed parameters
-- may be read, but cannot escape even through an enclosing aggregate.
def borrowed (ts : Types) (i : Idx) : Bool := property ts i fun prior f =>
  match f with
  | .view _ | .slice _ => true
  | _ => f.children.any prior

def affine (ts : Types) (i : Idx) : Bool := property ts i fun prior f =>
  match f with
  | .vec .. | .buffer .. | .text => true
  | .record _ _ _ copy | .enumeration _ _ _ copy => !copy
  | .tuple is => is.any prior
  | .array j _ => prior j
  | _ => false

def intern (f : Form) : Check Idx := do
  let s ← get
  if let some (_,i) := s.types.zipIdx.find? (fun (c,_) => decide (c.form = f)) then return i
  guard (s.types.length < 4096)
  let plan ← need (layout s.target s.types f)
  set {s with types := s.types ++ [Cell.mk f plan]}
  return s.types.length

def primitive (name : Bytes) : Option Form := do
  if name == bytes "bool" then return .boolean
  if name == bytes "str" then return .text
  for (bits,k) in [(8,"8"),(16,"16"),(32,"32"),(64,"64")] do
    if name == bytes ("i" ++ k) then return .int bits true
    if name == bytes ("u" ++ k) then return .int bits false
    if bits ≥ 32 && name == bytes ("f" ++ k) then return .float bits
  none

def instantiation (gs : List Generic) (args : List Idx) : Check Subst := do
  guard (gs.length == args.length && gs.all fun g => g.bounds.isEmpty && g.initial.isNone)
  return (gs.map (spelling ·.name)).zip args

private def copyAttr (attrs : List Attribute) : Check Bool := do
  if attrs.isEmpty then return false
  let [⟨[k],args⟩] := attrs | failure
  guard (k == bytes "derive" && !args.isEmpty)
  let names ← args.mapM fun arg => do
    let (none,.name n) := arg | failure
    guard (["Eq","Copy"].any (bytes · == n))
    return n
  guard (Reader.distinct names)
  return names.contains (bytes "Copy")

private def members (sub : Ty → Check Idx) (fs : List Field) : Check (List Member) :=
  fs.mapM fun f => do
    guard (f.attrs.isEmpty && f.initial.isNone)
    return ⟨spelling f.name,← sub f.ty,f.vis == .priv⟩

def vectorType (i : Idx) : Check Idx := do
  guard ((← form i) matches .int .. | .float _ | .boolean)
  intern (.vec i (← intern (.buffer i)))

def namedType (sub : Scope → List Symbol → Ty → Check Idx) (s : Scope)
    (active : List Symbol) (p : Path) (args : List Idx) : Check Idx := do
  if let [x] := p then
    if let some t := s.subst.lookup x then
      guard args.isEmpty
      return t
    if let some f := primitive x then
      guard args.isEmpty
      return ← intern f
    if x == bytes "buf" then
      let [i] := args | failure
      guard ((← form i) matches .int .. | .float _ | .boolean)
      return ← intern (.buffer i)
  if p == [bytes "Vec"] || p == [bytes "std",bytes "Vec"] then
    let [i] := args | failure
    return ← vectorType i
  let d ← ask (.use s.origin p)
  guard (!active.contains d.symbol)
  let more := d.symbol :: active
  match d.decl.item with
  -- A named refinement requires its own rule semantics. In particular
  -- there is no rule-free type synonym in the source language.
  | .alias .. => failure
  | .record gs fields =>
    let env : Scope := {origin := d.origin, subst := ← instantiation gs args}
    let copy ← copyAttr d.decl.attrs
    let fs ← members (sub env more) fields
    let ts := (← get).types
    guard (!copy || !fs.any fun m => affine ts m.ty)
    intern (.record d.symbol args fs copy)
  | .enumeration gs variants =>
    let env : Scope := {origin := d.origin, subst := ← instantiation gs args}
    let copy ← copyAttr d.decl.attrs
    let arms ← variants.mapM fun v => do
      guard (v.attrs.isEmpty && v.vis != .priv)
      let fs ← if v.positional.isEmpty then members (sub env more) v.fields
        else v.positional.mapM fun t => do return Member.mk [] (← sub env more t) false
      return Arm.mk (spelling v.name) fs (!v.positional.isEmpty)
    let ts := (← get).types
    guard (!copy || !arms.any fun a => a.fields.any fun m => affine ts m.ty)
    intern (.enumeration d.symbol args arms copy)
  | _ => failure

def resolveTy : Nat → Scope → List Symbol → Ty → Check Idx
  | 0,_,_,_ => failure
  | n+1,s,active,ty => do
    spend
    let sub := resolveTy n s active
    match ty with
    | .named p args => namedType (resolveTy n) s active (pathOf p) (← args.mapM sub)
    | .tuple [] => intern .unit
    | .tuple items => intern (.tuple (← items.mapM sub))
    | .slice elem => intern (.slice (← sub elem))
    | .array elem len => intern (.array (← sub elem) len)
    | .simd lane count =>
      if lane == bytes "bool" then return ← intern (.mask count)
      let some (.float bits) := primitive lane | failure
      intern (.lanes bits count false)
    | .view t => intern (.view (← sub t))
    | .arrow .. => failure

def Scope.typeOf (s : Scope) := resolveTy maxDepth s []

-- Reserved by Blood 0.0.27 (ir/export_name and codegen/runtime_sigs).
-- Runtime hooks are exact names; blood_rt_ itself is a legal prefix.
private def reservedExports : List String := [
  "main","environ","memory",
  "blood_restore_abnormal_exit","blood_restore_abnormal_exit_async","blood_rt_det_entry",
  "blood_rt_det_hook","blood_rt_lockdep_atfork_child","blood_rt_lockdep_atfork_parent",
  "blood_rt_lockdep_atfork_prepare","blood_rt_lockdep_tls_dtor","blood_rt_pool_entry",
  "blood_rt_pool_entry_win","blood_rt_pool_hook","blood_rt_preempt_poll","blood_rt_profile_exit",
  "blood_rt_run_job","blood_rt_scope_unwind","blood_rt_thread_entry","blood_rt_thread_entry_win",
  "blood_run_on_signal","blood_sys_linux_sig_tls_dtor","blood_term_on_sigcont",
  "blood_term_on_signal","blood_term_on_winch","blood_term_wake","blood_term_win_ctrl_handler",
  "blood_term_win_write_worker","blood_watch_darwin_fs_event","blood_watch_darwin_queue_nop",
  "blood_win_console_ctrl_handler","blood_win_fls_dtor",
  "CloseHandle","CreateFileW","FreeLibrary","GetCurrentProcess","GetCurrentThreadStackLimits",
  "GetEnvironmentVariableW","GetLastError","GetModuleFileNameA","GetModuleFileNameW",
  "GetModuleHandleExA","GetProcAddress","GetStdHandle","IsProcessorFeaturePresent",
  "LoadLibraryExA","RtlCaptureStackBackTrace","RtlLookupFunctionEntry","SetEnvironmentVariableW",
  "SetErrorMode","SetLastError","SetStdHandle","SetThreadStackGuarantee","SetUnhandledExceptionFilter",
  "TerminateProcess","WaitOnAddress","WakeByAddressAll","WakeByAddressSingle","WriteFile",
  "_NSGetEnviron","__errno","__errno_location","__error","__getdirentries64","__p__environ",
  "_aligned_free","_aligned_malloc","_dup2","_errno","_exit","_longjmp","_putenv_s","_setjmp",
  "_setjmpex","_setmode","atexit","calloc","cfmakeraw","clock_gettime","clock_gettime_nsec_np",
  "close","dlopen","dlsym","dprintf","dup2","fclose","fflush","fopen","fprintf","free","fstat",
  "getauxval","getdents64","getenv","getpagesize","getpid","isatty","kevent64","kill","kqueue",
  "longjmp","madvise","malloc","memchr","memcmp","memcpy","memmove","memset","mkdir","mmap",
  "mprotect","munmap","open","os_sync_wait_on_address","os_sync_wake_by_address_all",
  "os_sync_wake_by_address_any","pipe","posix_memalign","pread","printf","pthread_attr_destroy",
  "pthread_attr_init","pthread_attr_setstacksize","pthread_create","pthread_detach","pthread_join",
  "pthread_mutex_destroy","pthread_mutex_init","pthread_mutex_lock","pthread_mutex_unlock",
  "putchar","raise","read","realloc","rename","sched_getaffinity","sched_yield","sigaction",
  "sigaltstack","sigprocmask","snprintf","strcmp","strlen","strtod","strtoll","strtoull",
  "syscall","sysconf","tcgetattr","tcsetattr","unlink","unsetenv","waitpid","write"]

private def exportName (quoted : Bytes) : Bool :=
  let name := quoted.dropLast
  let letter := fun c : Nat => c == 95 || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
  quoted.getLast? == some 34 && name.head?.any letter && name.all (fun c => letter c || decimal c) &&
    !(bytes "__blood_").isPrefixOf name && !reservedExports.any (fun s => bytes s == name)

private def validAttr (a : Attribute) : Bool :=
  match a.path,a.args with
  | [k],[] => ["oath","inline","cold"].any (bytes · == k)
  | [k],[(none,.literal (34::tail))] => k == bytes "export" && exportName tail
  | [k],[(none,.name v)] => k == bytes "inline" && ["always","never"].any (bytes · == v)
  | _,_ => false

private def exportScalar : Form → Bool
  | .boolean | .int .. | .float .. => true
  | _ => false

-- Blood's C ABI admits fixed arrays and small numeric vectors inside
-- a flat slice. The supported nominal types have no C representation.
private def flatElement (ts : Types) : Nat → Idx → Bool
  | 0,i => (byIndex ts i).any (fun c => exportScalar c.form)
  | depth+1,i => (byIndex ts i).any fun c =>
    match c.form with
    | .array elem n => n != 0 && flatElement ts depth elem
    | .lanes bits count false => [2,4,8,16].contains count && bits*count ≤ 128
    | f => exportScalar f

private def exportParam (ts : Types) (mode : Binder) (f : Form) : Bool :=
  mode != .move && match f with
    | .slice elem => flatElement ts 16 elem
    | _ => exportScalar f

-- Blood's provide_fn_is_entry distinguishes a namespace's main from
-- a member named main. Package descriptors with explicit entry overrides
-- are outside this fragment.
private def rootKind (d : Located) (f : Function) (exported : Bool) : RootKind :=
  if exported then .exported
  else if d.decl.vis != .priv && f.generics.isEmpty && f.params.isEmpty &&
      d.symbol.path.getLast? == some (bytes "main") &&
      d.symbol.path.dropLast.getLast?.all (fun ns => ns.head?.any fun c => 97 ≤ c && c ≤ 122)
    then .main
  else .ordinary

def specialize (d : Located) (args : List Idx) : Check Job := do
  match d.decl.item with
  | .function f =>
    let attrs := d.decl.attrs
    guard (attrs.all validAttr)
    let keys := attrs.filterMap fun a => a.path.head?
    guard (Reader.distinct keys && !(keys.contains (bytes "inline") && keys.contains (bytes "cold")))
    let exported := keys.contains (bytes "export")
    guard (!exported || f.generics.isEmpty)
    guard (f.origins.isNone && f.needs.isNone && f.fails.isNone)
    let env := Scope.mk d.origin (← instantiation f.generics args) (rootKind d f exported)
    let ps ← f.params.mapM fun p => do
      guard (p.initial.isNone && p.attrs.isEmpty)
      let i ← env.typeOf p.ty
      if exported then guard (exportParam (← get).types p.access (← form i))
      else guard (p.access == .view || !borrowed (← get).types i)
      return Input.mk (spelling p.name) p.access i
    let ret ← match f.result with
      | some ty => env.typeOf ty
      | none => intern .unit
    guard (!borrowed (← get).types ret)
    if exported then
      let result ← form ret
      guard (result == .unit || exportScalar result)
    return ⟨d,env,⟨d.symbol,args,ps,ret,false⟩⟩
  | .constant ty _ =>
    guard (args.isEmpty && d.decl.attrs.isEmpty)
    let env : Scope := {origin := d.origin, subst := []}
    return ⟨d,env,⟨d.symbol,[],[],← env.typeOf ty,true⟩⟩
  | _ => failure

def schedule (job : Job) : Check Unit := do
  let s ← get
  if s.jobs.any (fun j => decide (j.sig = job.sig)) then return
  guard (s.jobs.length < 2048)
  set {s with jobs := s.jobs ++ [job]}

end Oath.Source
