/-
Definitions for the finite statements of Section 4.3 of the paper (conditions of Theorem 5).

This file is the part that a reader has to read.  It defines the data of one file of
coefficients, the fields, the matrix `F` of the pointwise inequality at a point, the
control matrices of a box, and the proposition `Slab.Certified`.

Notation of the paper.  `y = (v, p1, p2)` is numbered 0, 1, 2.  The vector `Z` has the
12 entries `m11, m12, m22, y0, y1, y2, eta0, eta1, eta2, zeta0, zeta1, zeta2` (numbers 0 to 11),
with `eta = w1 y`, `zeta = w2 y` (`w*` in place of `w` for `xi ≤ 1`).  The 19 stored functions
are numbered `S00, f, S02, S11, g, S22` (0 to 5), the entries `00, 01, 02, 11, 12, 22` of `T1`
(6 to 11) and of `T2` (12 to 17), and `omega` (18).  `S01 = delta f` and `S12 = delta g` with
`delta = z1 + d`.

All matrices are symmetric.  A 12 x 12 matrix is stored as 144 numbers, entry `(p, q)` at
the place `12 p + q`.  Integer control matrices are stored by their upper triangle.
-/
import Payne.Rat
import Payne.IntForm

namespace Payne

/-! ### Constants of the paper (Section 4.1) -/

/-- `kappa = 73/4`. -/
def kappa : Q := ⟨73, 4⟩

/-- `X = 37/8`: the fields are constant outside `[-d_+, X] x [-X, X]`. -/
def X : Q := ⟨37, 8⟩

def half : Q := ⟨1, 2⟩

/-- `Q(r^2) = (3 - 3 xi + xi^2) / kappa` with `xi = r^2 / kappa`; `h^2 = r^2 Q` for `xi ≤ 1`. -/
def profQ (u : Q) : Q :=
  let xi := u / kappa
  (3 - 3 * xi + xi * xi) / kappa

/-- The derivative of `h^2 = 1 - (1 - xi)^3` with respect to `r^2`. -/
def profD (u : Q) : Q :=
  let xi := u / kappa
  3 * (1 - xi) * (1 - xi) / kappa

/-- The values of the 19 functions outside the rectangle (equation (outside), with `f = g = 0`). -/
def outsideConst (f : Nat) : Q :=
  match f with
  | 0 => ⟨77, 64⟩
  | 3 => ⟨35, 64⟩
  | 5 => ⟨35, 64⟩
  | 6 => ⟨1, 64⟩
  | 7 => ⟨41, 64⟩
  | 9 => ⟨1, 64⟩
  | 11 => ⟨1, 64⟩
  | 14 => ⟨41, 64⟩
  | 18 => ⟨-60, 64⟩
  | _ => 0

/-- The sign of function `f` under `z2 → -z2`: entries of `S` and `T1` change sign once for
each index equal to 2, entries of `T2` have the opposite sign, `omega` does not change. -/
def parSign (f : Nat) : Int :=
  if f = 18 then 1
  else
    let k := f % 6
    let s : Int := if k = 2 ∨ k = 4 then -1 else 1
    if f / 6 = 2 then -s else s

/-! ### One data file -/

/-- The content of one file of coefficients (Table A1 of the paper). -/
structure Slab where
  dm : Q
  dp : Q
  ka : Q
  ph : Array Q
  b0 : Q
  b1 : Array Q
  b2 : Array Q
  C : Array (Array (Array Q))
  rho : Array Q
  far : Array Q

namespace Slab

/-- Number of B-splines in `z1`. -/
def n1 (s : Slab) : Nat := s.b1.size + 2
/-- Number of B-splines in `z2` (the break points are reflected to `z2 < 0`). -/
def n2 (s : Slab) : Nat := 2 * s.b2.size + 1

/-- Coefficient `C[f, i, j]`. -/
def coef (s : Slab) (f i j : Nat) : Q := ((s.C.getD f #[]).getD i #[]).getD j 0

/-- Knots in `z1`: the first and the last break point four times, the others once. -/
def knots1 (s : Slab) : Array Q :=
  let a := s.b1.getD 0 0
  let z := s.b1.getD (s.b1.size - 1) 0
  #[a, a, a] ++ s.b1 ++ #[z, z, z]

/-- Knots in `z2`: the break points and their mirror images. -/
def knots2 (s : Slab) : Array Q :=
  let z := s.b2.getD (s.b2.size - 1) 0
  #[-z, -z, -z] ++ ((s.b2.toList.drop 1).reverse.map Q.neg).toArray ++ s.b2 ++ #[z, z, z]

/-- Knots of `Upsilon` on `[0, X]`. -/
def knots0 (s : Slab) : Array Q :=
  let a := s.b2.getD 0 0
  let z := s.b2.getD (s.b2.size - 1) 0
  #[a, a, a] ++ s.b2 ++ #[z, z, z]

end Slab

/-- A file together with its knot vectors. -/
structure Ctx where
  s : Slab
  k1 : Array Q
  k2 : Array Q
  k0 : Array Q

def Slab.ctx (s : Slab) : Ctx := ⟨s, s.knots1, s.knots2, s.knots0⟩

/-! ### Cubic B-splines (recursion of Cox and de Boor) -/

/-- `a / b`, and `0` if `b = 0` (the convention of the recursion at repeated knots). -/
def ratio (a b : Q) : Q := if b.num = 0 then 0 else a / b

/-- The polynomial that the B-spline of degree `p` with first knot `k_j` equals on the knot
cell `[k_i, k_{i+1}]`, at the point `x`. -/
def bspl (k : Array Q) (i : Nat) : Nat → Nat → Q → Q
  | 0, j, _ => if j = i then 1 else 0
  | p+1, j, x =>
    ratio (x - k.getD j 0) (k.getD (j+p+1) 0 - k.getD j 0) * bspl k i p j x +
    ratio (k.getD (j+p+2) 0 - x) (k.getD (j+p+2) 0 - k.getD (j+1) 0) * bspl k i p (j+1) x

/-- The derivative of the cubic B-spline with first knot `k_j` on the cell `i`. -/
def dbspl (k : Array Q) (i j : Nat) (x : Q) : Q :=
  3 * (ratio (bspl k i 2 j x) (k.getD (j+3) 0 - k.getD j 0) -
       ratio (bspl k i 2 (j+1) x) (k.getD (j+4) 0 - k.getD (j+1) 0))

/-- Values and derivatives at `x` of the four cubic B-splines `i-3, ..., i` on the cell `i`. -/
structure Row where
  v : Array Q
  d : Array Q
deriving Inhabited

def row (k : Array Q) (i : Nat) (x : Q) : Row :=
  ⟨(Array.range 4).map fun a => bspl k i 3 (i - 3 + a) x,
   (Array.range 4).map fun a => dbspl k i (i - 3 + a) x⟩

def sum4 (f : Nat → Q) : Q := f 0 + f 1 + f 2 + f 3

/-- A value with its derivatives in `z1` and `z2`. -/
structure Jet where
  v : Q
  d1 : Q
  d2 : Q
deriving Inhabited

/-- For a fixed `z2` (row `r2`) and each of the 19 functions: the sums over the second
index of the coefficients, with the values and with the derivatives of the B-splines. -/
def Ctx.part (c : Ctx) (i1 i2 : Nat) (r2 : Row) : Array (Array Q × Array Q) :=
  (Array.range 19).map fun f =>
    ((Array.range 4).map fun a =>
        sum4 fun b => c.s.coef f (i1 - 3 + a) (i2 - 3 + b) * r2.v.getD b 0,
     (Array.range 4).map fun a =>
        sum4 fun b => c.s.coef f (i1 - 3 + a) (i2 - 3 + b) * r2.d.getD b 0)

/-- The 19 stored functions with their first derivatives at a point of the cell `(i1, i2)`:
`sum_{a,b} C[f, i1-3+a, i2-3+b] N_a(z1) N_b(z2)`. -/
def jetsAt (r1 : Row) (pt : Array (Array Q × Array Q)) : Array Jet :=
  pt.map fun t =>
    ⟨sum4 fun a => r1.v.getD a 0 * t.1.getD a 0,
     sum4 fun a => r1.d.getD a 0 * t.1.getD a 0,
     sum4 fun a => r1.v.getD a 0 * t.2.getD a 0⟩

/-- Replace `f` and `g` by `S01 = delta f` and `S12 = delta g`, where `delta = z1 + d` has
the derivative 1 in `z1` (equation (affine)). -/
def withDelta (delta : Q) (j : Array Jet) : Array Jet :=
  let fix := fun (t : Jet) => (⟨delta * t.v, t.v + delta * t.d1, delta * t.d2⟩ : Jet)
  (j.modify 1 fix).modify 4 fix

/-! ### The matrix `F` of the pointwise inequality (Section 4.2) -/

/-- The coefficients at a point of the terms with `V` and `w`. -/
structure Coef where
  /-- `(V - 1) h^2` -/
  cV : Q
  /-- `h^2 |w|^2 = cW (|eta|^2 + |zeta|^2)` per unit of `sigma` -/
  cW : Q
  /-- `w . grad h^2 = cH w1` -/
  cH : Q
  /-- `h^2 w . grad sigma = (g11 d1 sigma + g12 d2 sigma) w1 + (g21 d1 sigma + g22 d2 sigma) w2` -/
  g11 : Q
  g12 : Q
  g21 : Q
  g22 : Q

/-- `xi ≤ 1`, with `w = (2 / r^2) (z w1 + z^perp w2)` (equation (regular)). -/
def coefInside (z1 z2 : Q) : Coef :=
  let u := z1 * z1 + z2 * z2
  let q := profQ u
  ⟨q * (1 - u), 4 * q, 4 * profD u, 2 * q * z1, 2 * q * z2, -(2 * q * z2), 2 * q * z1⟩

/-- `xi ≥ 1`, `h = 1`, with a value `V` for the potential. -/
def coefOutside (V : Q) : Coef := ⟨V - 1, 1, 0, 1, 0, 0, 1⟩

/-- The chord of `1 / r^2` over `u0 ≤ r^2 ≤ u1`, at the point `z`. -/
def chord (u0 u1 z1 z2 : Q) : Q := (u0 + u1 - (z1 * z1 + z2 * z2)) / (u0 * u1)

abbrev Mat := Array Q

/-- Add the term `c Z_p Z_q` to the quadratic form with the symmetric matrix `F`. -/
def addTerm (F : Mat) (p q : Nat) (c : Q) : Mat :=
  if p = q then F.modify (12 * p + p) (· + c)
  else (F.modify (12 * p + q) (· + c * half)).modify (12 * q + p) (· + c * half)

/-- Place of the entry `(i, l)` of a symmetric 3 x 3 matrix in the order 00, 01, 02, 11, 12, 22. -/
def symIdx (i l : Nat) : Nat :=
  let a := Nat.min i l
  let b := Nat.max i l
  if a = 0 then b else if a = 1 then 2 + b else 5

/-- Places in `Z` of `d_1 y = (p1, m11, m12)`. -/
def d1y : Nat → Nat
  | 0 => 4
  | 1 => 0
  | _ => 1

/-- Places in `Z` of `d_2 y = (p2, m12, m22)`. -/
def d2y : Nat → Nat
  | 0 => 5
  | 1 => 1
  | _ => 2

/-- The symmetric matrix `F` with `Z^T F Z` equal to the left side of the pointwise
inequality: `(tr m)^2 - |p|^2 - (V-1) h^2 sigma + h^2 sigma |w|^2 + w . grad(h^2 sigma) + D`,
where `sigma = y^T S y` and `D` is the divergence (equation (divergence)).  `j` holds the
19 functions (with `S01`, `S12` in places 1 and 4) and their derivatives at the point. -/
def formF (co : Coef) (j : Array Jet) : Mat := Id.run do
  let J := fun (n : Nat) => j.getD n default
  let mut F : Mat := Array.replicate 144 0
  -- (tr m)^2 - |p|^2
  F := addTerm F 0 0 1
  F := addTerm F 2 2 1
  F := addTerm F 0 2 2
  F := addTerm F 4 4 (-1)
  F := addTerm F 5 5 (-1)
  for i in [0:3] do
    for l in [0:3] do
      let k := symIdx i l
      let S := J k
      -- -(V-1) h^2 sigma
      F := addTerm F (3+i) (3+l) (-(co.cV * S.v))
      -- terms with w1 (eta = w1 y)
      F := addTerm F (6+i) (6+l) (co.cW * S.v)
      F := addTerm F (6+i) (3+l) (co.g11 * S.d1 + co.g12 * S.d2 + co.cH * S.v)
      F := addTerm F (6+i) (d1y l) (2 * co.g11 * S.v)
      F := addTerm F (6+i) (d2y l) (2 * co.g12 * S.v)
      -- terms with w2 (zeta = w2 y)
      F := addTerm F (9+i) (9+l) (co.cW * S.v)
      F := addTerm F (9+i) (3+l) (co.g21 * S.d1 + co.g22 * S.d2)
      F := addTerm F (9+i) (d1y l) (2 * co.g21 * S.v)
      F := addTerm F (9+i) (d2y l) (2 * co.g22 * S.v)
      -- y^T (d1 T1 + d2 T2) y + 2 y^T T1 d1 y + 2 y^T T2 d2 y
      let T1 := J (6 + k)
      let T2 := J (12 + k)
      F := addTerm F (3+i) (3+l) (T1.d1 + T2.d2)
      F := addTerm F (3+i) (d1y l) (2 * T1.v)
      F := addTerm F (3+i) (d2y l) (2 * T2.v)
  -- 2 omega det m + d1 omega (p1 m22 - p2 m12) - d2 omega (p1 m12 - p2 m11)
  let o := J 18
  F := addTerm F 0 2 (2 * o.v)
  F := addTerm F 1 1 (-(2 * o.v))
  F := addTerm F 4 2 o.d1
  F := addTerm F 5 1 (-o.d1)
  F := addTerm F 4 1 (-o.d2)
  F := addTerm F 5 0 o.d2
  return F

/-! ### Boxes -/

/-- The closed box `[a1, b1] x [a2, b2]`. -/
structure Box where
  a1 : Q
  b1 : Q
  a2 : Q
  b2 : Q

/-- The four coordinates are fractions with positive denominators.  Without this condition the
"box" with coordinates `0/0` would contain every pair under `Q.le`. -/
def Box.Pos (B : Box) : Prop :=
  0 < B.a1.den ∧ 0 < B.b1.den ∧ 0 < B.a2.den ∧ 0 < B.b2.den

def Box.contains (B : Box) (z1 z2 : Q) : Prop :=
  Q.le B.a1 z1 = true ∧ Q.le z1 B.b1 = true ∧ Q.le B.a2 z2 = true ∧ Q.le z2 B.b2 = true

/-- The two halves of a box, cut in `z1` (`dir = true`) or in `z2`. -/
def Box.halves (B : Box) (dir : Bool) : Box × Box :=
  if dir then
    let m := (B.a1 + B.b1) * half
    (⟨B.a1, m, B.a2, B.b2⟩, ⟨m, B.b1, B.a2, B.b2⟩)
  else
    let m := (B.a2 + B.b2) * half
    (⟨B.a1, B.b1, B.a2, m⟩, ⟨B.a1, B.b1, m, B.b2⟩)

/-- Smallest and largest value of `x^2` for `a ≤ x ≤ b`. -/
def sqLo (a b : Q) : Q := if Q.le a 0 && Q.le 0 b then 0 else Q.min (a * a) (b * b)
def sqHi (a b : Q) : Q := Q.max (a * a) (b * b)

/-- Bounds `rlo ≤ r^2 ≤ rhi` on the box. -/
def Box.rlo (B : Box) : Q := sqLo B.a1 B.b1 + sqLo B.a2 B.b2
def Box.rhi (B : Box) : Q := sqHi B.a1 B.b1 + sqHi B.a2 B.b2

/-- End points of the chord on a box of the region `xi ≥ 1`: `u0 = max(rlo, kappa)` and
`u1 = max(rhi, u0 (1 + 2^-20))`. -/
def Box.u0 (B : Box) : Q := Q.max B.rlo kappa
def Box.u1 (B : Box) : Q := Q.max B.rhi (B.u0 * ⟨1048577, 1048576⟩)

/-- The two regions: `xi ≤ 1` (degrees 10 and 9 of the entries of `F`) and `xi ≥ 1`
(degrees 6 and 5). -/
inductive Region where
  | inside
  | outside
deriving DecidableEq

def Region.deg1 : Region → Nat
  | .inside => 10
  | .outside => 6

def Region.deg2 : Region → Nat
  | .inside => 9
  | .outside => 5

/-- The point `a + (b - a) k / 16`. -/
def nodeAt (a b : Q) (k : Nat) : Q := a + (b - a) * ⟨(k : Int), 16⟩

/-- The box lies in the strip `z1 ≤ -d_-`. -/
def Ctx.strip (c : Ctx) (B : Box) : Bool := Q.le B.b1 (-c.s.dm)

/-- The two tested values of `delta = z1 + d`: `z1 + d_+` (`upper`), and `max(z1 + d_-, 0)`,
which is `0` on a box in the strip and `z1 + d_-` on a box to the right of it. -/
def Ctx.delta (c : Ctx) (B : Box) (upper : Bool) (z1 : Q) : Q :=
  if upper then z1 + c.s.dp else if c.strip B then 0 else z1 + c.s.dm

/-- The matrices `F` at the nodes `(a1 + (b1-a1) k/16, a2 + (b2-a2) l/16)`, `k ≤ deg1`,
`l ≤ deg2`, of a box in the cell `(i1, i2)`; node `(k, l)` at the place `k (deg2+1) + l`. -/
def Ctx.nodes (c : Ctx) (B : Box) (i1 i2 : Nat) (reg : Region) (upper : Bool) : Array Mat :=
  let n1 := reg.deg1
  let n2 := reg.deg2
  let rows1 := (Array.range (n1+1)).map fun k => row c.k1 i1 (nodeAt B.a1 B.b1 k)
  let parts := (Array.range (n2+1)).map fun l => c.part i1 i2 (row c.k2 i2 (nodeAt B.a2 B.b2 l))
  let u0 := B.u0
  let u1 := B.u1
  (Array.range ((n1+1)*(n2+1))).map fun idx =>
    let k := idx / (n2+1)
    let l := idx % (n2+1)
    let z1 := nodeAt B.a1 B.b1 k
    let z2 := nodeAt B.a2 B.b2 l
    let j := withDelta (c.delta B upper z1) (jetsAt (rows1.getD k default) (parts.getD l #[]))
    let co := match reg with
      | .inside => coefInside z1 z2
      | .outside => coefOutside (chord u0 u1 z1 z2)
    formF co j

/-! ### Control matrices -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

/-- `s^n` times the Bernstein polynomial number `i` of degree `n` at the point `k / s`. -/
def bw (s n i k : Nat) : Int := ((binom n i * k ^ i * (s - k) ^ (n - i) : Nat) : Int)

/-- Place of the entry `(p, q)`, `p ≤ q < 12`, in the upper triangle. -/
def tri (p q : Nat) : Nat := p * (25 - p) / 2 + (q - p)

/-- `sum_{t<n} a t * v t` for vectors `v t` of length `len`. -/
def lin (len n : Nat) (a : Nat → Int) (v : Nat → Array Int) : Array Int :=
  (Array.range len).map fun e => sumTo n fun t => a t * (v t).getD e 0

/-- Control matrices with a common denominator: the control matrix `(i, j)` is
`g[i (n2+1) + j] / den` (upper triangle). -/
structure Net where
  den : Int
  g : Array (Array Int)

/-- Entry `(p, q)` of the control matrix number `t`, times `den`. -/
def Net.at (N : Net) (t p q : Nat) : Int :=
  (N.g.getD t #[]).getD (tri (Nat.min p q) (Nat.max p q)) 0

/-- The values of `den 16^(n1+n2) sum_{i,j} beta_i(k/16) beta_j(l/16) F_ij` at all nodes
`(k, l)` (place `k (n2+1) + l`, upper triangle): first the sums over `j`, then over `i`. -/
def Net.nodeValues (N : Net) (n1 n2 : Nat) : Array (Array Int) :=
  let H := (Array.range ((n1+1)*(n2+1))).map fun idx =>
    -- place i (n2+1) + l
    let i := idx / (n2+1)
    let l := idx % (n2+1)
    lin 78 (n2+1) (fun j => bw 16 n2 j l) (fun j => N.g.getD (i*(n2+1)+j) #[])
  (Array.range ((n1+1)*(n2+1))).map fun idx =>
    let k := idx / (n2+1)
    let l := idx % (n2+1)
    lin 78 (n1+1) (fun i => bw 16 n1 i k) (fun i => H.getD (i*(n2+1)+l) #[])

/-- The Bernstein form with the control matrices of `N` agrees with the matrices `E` at all
nodes, in all 144 entries: `E_kl = sum_{i,j} beta_i(k/16) beta_j(l/16) G_ij / den`. -/
def NodeAgree (E : Array Mat) (N : Net) (n1 n2 : Nat) : Prop :=
  ∀ k, k < n1 + 1 → ∀ l, l < n2 + 1 → ∀ p, p < 12 → ∀ q, q < 12 →
    0 < ((E.getD (k*(n2+1)+l) #[]).getD (12*p+q) 0).den ∧
    ((E.getD (k*(n2+1)+l) #[]).getD (12*p+q) 0).num * (N.den * 16 ^ (n1+n2)) =
      ((N.nodeValues n1 n2).getD (k*(n2+1)+l) #[]).getD (tri (Nat.min p q) (Nat.max p q)) 0 *
        (((E.getD (k*(n2+1)+l) #[]).getD (12*p+q) 0).den : Int)

/-- The nine pairs of products: form number `l` is `Z_a Z_b - Z_c Z_d`
(`y_i eta_j - y_j eta_i`, `y_i zeta_j - y_j zeta_i`, `eta_i zeta_j - eta_j zeta_i`). -/
def ki : Nat → Nat × Nat × Nat × Nat
  | 0 => (3, 7, 4, 6)
  | 1 => (3, 8, 5, 6)
  | 2 => (4, 8, 5, 7)
  | 3 => (3, 10, 4, 9)
  | 4 => (3, 11, 5, 9)
  | 5 => (4, 11, 5, 10)
  | 6 => (6, 10, 7, 9)
  | 7 => (6, 11, 8, 9)
  | _ => (7, 11, 8, 10)

/-- `(p, q)` is `(a, b)` or `(b, a)`. -/
def hit (a b p q : Nat) : Bool := (p == a && q == b) || (p == b && q == a)

/-- Entry `(p, q)` of `2 N_l`, where `N_l` is the symmetric matrix of form number `l`:
`Z^T N_l Z = Z_a Z_b - Z_c Z_d`. -/
def nsign (l p q : Nat) : Int :=
  (if hit (ki l).1 (ki l).2.1 p q then 1 else 0) -
  (if hit (ki l).2.2.1 (ki l).2.2.2 p q then 1 else 0)

/-- `sum_l m_l (2 N_l)`. -/
def kmat (m : Nat → Int) (p q : Nat) : Int := sumTo 9 fun l => m l * nsign l p q

/-- `G / den + sum_l mu_l N_l ⪰ 2^-e I` with `mu_l = m_l / 2^20`, on integer vectors: for
all `x`, `2^-e |x|^2 ≤ x^T (G / den + sum_l mu_l N_l) x`.  (Both sides are multiplied by
`2^e 2^21 den`.) -/
def MarginOK (e : Nat) (den : Int) (G : Nat → Nat → Int) (m : Nat → Int) : Prop :=
  ∀ x : Nat → Int,
    den * 2 ^ 21 * normSq 12 x ≤ 2 ^ e * qf 12 (fun p q => 2 ^ 21 * G p q + den * kmat m p q) x

/-- There are multipliers with which the control matrix `G / den` passes with the margin `2^-e`. -/
def CtrlOK (e : Nat) (den : Int) (G : Nat → Nat → Int) : Prop := ∃ m : Nat → Int, MarginOK e den G m

/-! ### The test of a box (Section 4.3) -/

/-- The interval `[a, b]` lies in the knot cell `[k_i, k_{i+1}]`, and the cubic B-splines
`i-3, ..., i` exist. -/
def CellOK (k : Array Q) (i : Nat) (a b : Q) : Prop :=
  3 ≤ i ∧ i + 4 < k.size ∧ Q.le (k.getD i 0) a = true ∧ Q.le b (k.getD (i+1) 0) = true

/-- All control matrices of one region and one value of `delta` pass on the box. -/
def Ctx.NetOK (c : Ctx) (e : Nat) (B : Box) (i1 i2 : Nat) (reg : Region) (upper : Bool) : Prop :=
  ∃ N : Net, 0 < N.den ∧
    NodeAgree (c.nodes B i1 i2 reg upper) N reg.deg1 reg.deg2 ∧
    ∀ t, t < (reg.deg1+1) * (reg.deg2+1) → CtrlOK e N.den (N.at t)

/-- The box passes with the margin `2^-e`: its coordinates are rational numbers, it lies in one cell of the splines and on one side of `z1 = -d_-`; if it
meets `r^2 ≤ kappa` it passes with the formulas of `xi ≤ 1`, if it meets `r^2 ≥ kappa` with
those of `xi ≥ 1`, each for both values of `delta`. -/
def Ctx.LeafOK (c : Ctx) (e : Nat) (B : Box) : Prop :=
  ∃ i1 i2, B.Pos ∧ Q.le B.a1 B.b1 = true ∧ Q.le B.a2 B.b2 = true ∧
    CellOK c.k1 i1 B.a1 B.b1 ∧ CellOK c.k2 i2 B.a2 B.b2 ∧
    (Q.le B.b1 (-c.s.dm) = true ∨ Q.le (-c.s.dm) B.a1 = true) ∧
    (Q.lt kappa B.rlo = false →
      c.NetOK e B i1 i2 .inside false ∧ c.NetOK e B i1 i2 .inside true) ∧
    (Q.lt B.rhi kappa = false →
      c.NetOK e B i1 i2 .outside false ∧ c.NetOK e B i1 i2 .outside true)

/-! ### The mediator (equation (wall)) -/

/-- `Upsilon(t)` and `Upsilon'(t)` on the cell `l` of the knots `k0`. -/
def Ctx.ups (c : Ctx) (l : Nat) (t : Q) : Q × Q :=
  (sum4 fun b => c.s.rho.getD (l - 3 + b) 0 * bspl c.k0 l 3 (l - 3 + b) t,
   sum4 fun b => c.s.rho.getD (l - 3 + b) 0 * dbspl c.k0 l (l - 3 + b) t)

/-- At the node `(a1 + (b1-a1) k/4, a2 + (b2-a2) l/4)` (place `4 k + l`) the four numbers
`a11`, `a22`, `a02 + Upsilon`, `a00 + Upsilon'`, where `a = T1`. -/
def Ctx.wallNodes (c : Ctx) (B : Box) (i1 i2 l0 : Nat) : Array (Array Q) :=
  (Array.range 16).map fun idx =>
    let k : Nat := idx / 4
    let l : Nat := idx % 4
    let z1 := B.a1 + (B.b1 - B.a1) * ⟨(k : Int), 4⟩
    let t := B.a2 + (B.b2 - B.a2) * ⟨(l : Int), 4⟩
    let j := jetsAt (row c.k1 i1 z1) (c.part i1 i2 (row c.k2 i2 t))
    let u := c.ups l0 t
    #[(j.getD 9 default).v, (j.getD 11 default).v, (j.getD 8 default).v + u.1,
      (j.getD 6 default).v + u.2]

/-- The four functions of `wallNodes` have the bicubic Bernstein coefficients `g[4 i + j] / den`
on the box: agreement at the 16 nodes. -/
def WallAgree (E : Array (Array Q)) (N : Net) : Prop :=
  ∀ k, k < 4 → ∀ l, l < 4 → ∀ e, e < 4 →
    0 < ((E.getD (4*k+l) #[]).getD e 0).den ∧
    ((E.getD (4*k+l) #[]).getD e 0).num * (N.den * 4 ^ 6) =
      (sumTo 4 fun i => sumTo 4 fun j =>
        bw 4 3 i k * bw 4 3 j l * (N.g.getD (4*i+j) #[]).getD e 0) *
      (((E.getD (4*k+l) #[]).getD e 0).den : Int)

/-- All control values give `a11 > 0` and a positive definite matrix
`[[a22, a02 + Upsilon], [a02 + Upsilon, a00 + Upsilon']]`. -/
def WallPos (N : Net) : Prop :=
  ∀ t, t < 16 →
    0 < (N.g.getD t #[]).getD 0 0 ∧ 0 < (N.g.getD t #[]).getD 1 0 ∧
    0 < (N.g.getD t #[]).getD 3 0 ∧
    (N.g.getD t #[]).getD 2 0 * (N.g.getD t #[]).getD 2 0 <
      (N.g.getD t #[]).getD 1 0 * (N.g.getD t #[]).getD 3 0

/-- The mediator conditions pass on the box. -/
def Ctx.WallOK (c : Ctx) (B : Box) : Prop :=
  ∃ i1 i2 l0, B.Pos ∧ Q.le B.a1 B.b1 = true ∧ Q.le B.a2 B.b2 = true ∧
    CellOK c.k1 i1 B.a1 B.b1 ∧ CellOK c.k2 i2 B.a2 B.b2 ∧ CellOK c.k0 l0 B.a2 B.b2 ∧
    ∃ N : Net, 0 < N.den ∧ WallAgree (c.wallNodes B i1 i2 l0) N ∧ WallPos N

/-! ### The unbounded region -/

/-- The matrix `F` outside the rectangle for `V = 1 / kappa`: constant fields. -/
def farF : Mat :=
  formF (coefOutside (1 / kappa)) ((Array.range 19).map fun f => ⟨outsideConst f, 0, 0⟩)

/-- `farF = G / den`, entry by entry. -/
def FarAgree (den : Int) (G : Nat → Nat → Int) : Prop :=
  ∀ p, p < 12 → ∀ q, q < 12 → 0 < (farF.getD (12*p+q) 0).den ∧
    (farF.getD (12*p+q) 0).num * den = G p q * ((farF.getD (12*p+q) 0).den : Int)

/-- The matrix of the unbounded region passes with the margin `2^-e`. -/
def FarOK (e : Nat) : Prop :=
  ∃ (den : Int) (G : Nat → Nat → Int), 0 < den ∧ FarAgree den G ∧ CtrlOK e den G

/-- Outside the rectangle: `r^2 ≥ X^2 ≥ kappa`, and the mediator conditions hold with
`Upsilon = 0`, namely `a11 = a22 = a00 = 1/64` and `a02 = 0`. -/
def WallOutside : Prop :=
  Q.le kappa (X * X) = true ∧
  Q.lt 0 (outsideConst 9) = true ∧ Q.lt 0 (outsideConst 11) = true ∧
  Q.lt 0 (outsideConst 6) = true ∧ Q.eq (outsideConst 8) 0 = true

/-! ### The statement for one file -/

/-- `a` is strictly increasing. -/
def Increasing (a : Array Q) : Prop :=
  ∀ i, i < a.size - 1 → Q.lt (a.getD i 0) (a.getD (i+1) 0) = true

namespace Slab

/-- Every number of the file is a fraction with a positive denominator.  (The equalities of
`ConstsOK`, `GridOK`, `ParityOK` and `EdgeOK` are tested by cross-multiplication, which `0/0`
would pass.) -/
def DensOK (s : Slab) : Prop :=
  0 < s.dm.den ∧ 0 < s.dp.den ∧ 0 < s.ka.den ∧ 0 < s.b0.den ∧
  (∀ i, i < s.ph.size → 0 < (s.ph.getD i 0).den) ∧
  (∀ i, i < s.b1.size → 0 < (s.b1.getD i 0).den) ∧
  (∀ i, i < s.b2.size → 0 < (s.b2.getD i 0).den) ∧
  (∀ i, i < s.rho.size → 0 < (s.rho.getD i 0).den) ∧
  (∀ i, i < s.far.size → 0 < (s.far.getD i 0).den) ∧
  (∀ f, f < 19 → ∀ i, i < s.n1 → ∀ j, j < s.n2 → 0 < (s.coef f i j).den)

/-- Sizes of the arrays. -/
def SizesOK (s : Slab) : Prop :=
  2 ≤ s.b1.size ∧ 2 ≤ s.b2.size ∧ s.C.size = 19 ∧
  (∀ f, f < 19 → (s.C.getD f #[]).size = s.n1 ∧
    ∀ i, i < s.n1 → ((s.C.getD f #[]).getD i #[]).size = s.n2) ∧
  s.rho.size = s.b2.size + 2 ∧ s.ph.size = 2 ∧ s.far.size = 5

/-- The constants stored in the file are those of the paper: `kappa = 73/4`, the profile
`h^2 = 1 - (1 - xi)^2 (1 - xi)` (stored as `PH = (1, -1)`), the factor 2 of `w` (stored as `B0`),
and the constants outside the rectangle (stored as `far = (tau, K, c1, omega, cw)`). -/
def ConstsOK (s : Slab) : Prop :=
  Q.eq s.ka kappa = true ∧ Q.eq (s.ph.getD 0 0) 1 = true ∧ Q.eq (s.ph.getD 1 0) (-1) = true ∧
  Q.eq s.b0 2 = true ∧
  Q.eq (s.far.getD 0 0) (outsideConst 0) = true ∧ Q.eq (s.far.getD 1 0) (outsideConst 3) = true ∧
  Q.eq (s.far.getD 2 0) (2 * outsideConst 7) = true ∧
  Q.eq (s.far.getD 3 0) (outsideConst 18) = true ∧ Q.eq (s.far.getD 4 0) (outsideConst 6) = true

/-- `0 ≤ d_- < d_+`; the break points increase; those in `z1` start at `-d_+` or to the left of
it, those in `z2` start at `0`; both end at `X`. -/
def GridOK (s : Slab) : Prop :=
  Q.le 0 s.dm = true ∧ Q.lt s.dm s.dp = true ∧ Increasing s.b1 ∧ Increasing s.b2 ∧
  Q.le (s.b1.getD 0 0) (-s.dp) = true ∧ Q.eq (s.b2.getD 0 0) 0 = true ∧
  Q.eq (s.b1.getD (s.b1.size - 1) 0) X = true ∧ Q.eq (s.b2.getD (s.b2.size - 1) 0) X = true

/-- Parity under `z2 → -z2`. -/
def ParityOK (s : Slab) : Prop :=
  ∀ f, f < 19 → ∀ i, i < s.n1 → ∀ j, j < s.n2 →
    Q.eq (s.coef f i (s.n2 - 1 - j)) (Q.ofInt (parSign f) * s.coef f i j) = true

/-- The coefficients on the edges `z1 = X` and `z2 = X` are the constants of the paper, and
`Upsilon(X) = 0`. -/
def EdgeOK (s : Slab) : Prop :=
  (∀ f, f < 19 → ∀ j, j < s.n2 → Q.eq (s.coef f (s.n1 - 1) j) (outsideConst f) = true) ∧
  (∀ f, f < 19 → ∀ i, i < s.n1 → Q.eq (s.coef f i (s.n2 - 1)) (outsideConst f) = true) ∧
  Q.eq (s.rho.getD (s.rho.size - 1) 0) 0 = true

/-- The finite statements of Section 4.3 for one file of coefficients, with the margin
`eps0 = 2^-e` in the matrix inequalities.  A pair `z1 z2 : Q` with positive denominators is
a rational point; the two covering statements are proved for all pairs.  The boxes have
rational coordinates (`Box.Pos` is part of `LeafOK` and `WallOK`), they are closed and finitely
many, so a rectangle whose rational points they cover is covered. -/
structure Certified (s : Slab) (e : Nat) : Prop where
  dens : s.DensOK
  sizes : s.SizesOK
  consts : s.ConstsOK
  grid : s.GridOK
  parity : s.ParityOK
  edge : s.EdgeOK
  /-- finitely many boxes that pass cover the rational points of `[-d_+, X] x [0, X]` -/
  cover : ∃ L : List Box, (∀ B, B ∈ L → s.ctx.LeafOK e B) ∧
    ∀ z1 z2 : Q, Q.le (-s.dp) z1 = true → Q.le z1 X = true → Q.le 0 z2 = true →
      Q.le z2 X = true → ∃ B, B ∈ L ∧ B.contains z1 z2
  /-- finitely many boxes on which the mediator conditions pass cover the rational points of
  `[-d_+, -d_-] x [0, X]` -/
  wall : ∃ L : List Box, (∀ B, B ∈ L → s.ctx.WallOK B) ∧
    ∀ z1 t : Q, Q.le (-s.dp) z1 = true → Q.le z1 (-s.dm) = true → Q.le 0 t = true →
      Q.le t X = true → ∃ B, B ∈ L ∧ B.contains z1 t

end Slab

/-- The intervals `[d_-, d_+]` of the files join to `[a, b]`. -/
def Joined : List Slab → Q → Q → Prop
  | [], a, b => Q.eq a b = true
  | s :: r, a, b => Q.eq s.dm a = true ∧ Joined r s.dp b

end Payne
