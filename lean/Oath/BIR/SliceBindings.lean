import Oath.BIR.Symbolic

/- The slice walker still uses expressions with fields and byte arrays.
   Binding a word shifts the outer variables by two, reserving the
   second component for the existing payload convention. -/
namespace Oath.BIR.Slice

def extend (a b : α) (x : Nat → α) : Nat → α
  | 0 => a
  | 1 => b
  | i+2 => x i

mutual
def liftExpr : Expr → Expr
  | .input i => .input (i+2)
  | .field i => .field i
  | .lit n => .lit n
  | .add a b => .add (liftExpr a) (liftExpr b)
  | .sub a b => .sub (liftExpr a) (liftExpr b)
  | .mul a b => .mul (liftExpr a) (liftExpr b)
  | .div a d => .div (liftExpr a) d
  | .rem a d => .rem (liftExpr a) (liftExpr d)
  | .half a => .half (liftExpr a)
  | .narrow w a => .narrow w (liftExpr a)
  | .zip b w x y => .zip b w (liftExpr x) (liftExpr y)
  | .shl w x y => .shl w (liftExpr x) (liftExpr y)
  | .shr x y => .shr (liftExpr x) (liftExpr y)
  | .get a i => .get (liftBytes a) (liftExpr i)

def liftBytes : ByteExpr → ByteExpr
  | .buffer i => .buffer i
  | .fill v => .fill (liftExpr v)
  | .put a i v => .put (liftBytes a) (liftExpr i) (liftExpr v)
end

theorem lift_expr (e : Expr) :
    (liftExpr e).atState (extend a b x) w = e.atState x w := by
  induction e using Expr.rec
    (motive_2 := fun t => (liftBytes t).atState (extend a b x) w = t.atState x w)
    <;> simp only [liftExpr,liftBytes,Expr.atState,ByteExpr.atState, *] <;> rfl

theorem lift_bytes (t : ByteExpr) :
    (liftBytes t).atState (extend a b x) w = t.atState x w := by
  induction t using ByteExpr.rec
    (motive_1 := fun e => (liftExpr e).atState (extend a b x) w = e.atState x w)
    <;> first | apply lift_expr | simp only [liftBytes,ByteExpr.atState, *]

def liftTest : Test → Test
  | .lit b => .lit b
  | .flag i => .flag i
  | .eq a b => .eq (liftExpr a) (liftExpr b)
  | .ne a b => .ne (liftExpr a) (liftExpr b)
  | .le a b => .le (liftExpr a) (liftExpr b)
  | .lt a b => .lt (liftExpr a) (liftExpr b)
  | .fits t a => .fits t (liftExpr a)
  | .both a b => .both (liftTest a) (liftTest b)

def mapFrame (g : α → β) (f : Frame α) : Frame β :=
  ⟨f.block,f.pc,fun j => (f.get j).map g⟩

end Oath.BIR.Slice
