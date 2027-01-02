/-
Rational numbers for the statements about the data files.

A number is a pair `num / den`.  The type does not force `den > 0`: a pair with `den = 0`
is not a rational number, and under the comparisons below `0/0` is "equal" to everything.
The statements therefore require positive denominators where it matters (`Box.Pos` for the
boxes, `Slab.DensOK` for the numbers of a file, `0 < den` for every value at a node).  The
operations below are written to return a positive denominator when their arguments have
one, and the numbers read from a file are integers divided by `2^30`.  Order and equality
are defined by cross-multiplication, so they do not depend on whether a fraction is reduced.
-/
namespace Payne

/-- The rational number `num / den`. -/
structure Q where
  num : Int
  den : Nat
deriving DecidableEq, Repr

namespace Q

instance : Inhabited Q := ⟨⟨0, 1⟩⟩

/-- The reduced fraction `n / d` (and `0` if `d = 0`). -/
def mk' (n : Int) (d : Nat) : Q :=
  if d = 0 then ⟨0, 1⟩ else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : Int), d / g⟩

def ofInt (n : Int) : Q := ⟨n, 1⟩

instance : OfNat Q n := ⟨ofInt n⟩

def add (a b : Q) : Q := mk' (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
def sub (a b : Q) : Q := mk' (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)
def mul (a b : Q) : Q := mk' (a.num * b.num) (a.den * b.den)
def neg (a : Q) : Q := ⟨-a.num, a.den⟩

/-- `1 / a`, and `0` if `a = 0`. -/
def inv (a : Q) : Q :=
  if a.num = 0 then ⟨0, 1⟩
  else if 0 < a.num then ⟨(a.den : Int), a.num.toNat⟩
  else ⟨-(a.den : Int), (-a.num).toNat⟩

def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨neg⟩
instance : Div Q := ⟨div⟩

/-- `a ≤ b`. -/
def le (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
/-- `a < b`. -/
def lt (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
/-- `a = b` as numbers. -/
def eq (a b : Q) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def max (a b : Q) : Q := if le a b then b else a
def min (a b : Q) : Q := if le a b then a else b

theorem le_total (a b : Q) : le a b = true ∨ le b a = true := by
  unfold le
  rcases Int.le_total (a.num * (b.den : Int)) (b.num * (a.den : Int)) with h | h
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (decide_eq_true h)

end Q

end Payne
