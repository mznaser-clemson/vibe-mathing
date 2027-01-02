/-
The test.  `Slab.check s h` computes a truth value from a file of coefficients `s` and a
list of hints `h` (the boxes and the multipliers).  Nothing here is trusted: the theorems
of `Payne/Sound.lean` prove that `Slab.check s h = true` implies `s.Certified`, for
every `h`.
-/
import Payne.Defs

namespace Payne

/-- `p 0 && ... && p (n-1)`. -/
def allTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => allTo n p && p n

/-! ### Positive definite integer matrices -/

/-- The `n x n` table of `f`, entry `(i, j)` at the place `i n + j`. -/
def tab (n : Nat) (f : Nat → Nat → Int) : Array Int :=
  Array.ofFn (n := n * n) fun idx => f (idx.val / n) (idx.val % n)

def ent (n : Nat) (A : Array Int) (i j : Nat) : Int := A.getD (i * n + j) 0

/-- Elimination without fractions (Bareiss): every pivot is positive and every division by
the previous pivot is exact. -/
def pdA : (n : Nat) → Int → Array Int → Bool
  | 0, _, _ => true
  | n+1, prev, A =>
    let a := ent (n+1) A 0 0
    decide (0 < a) &&
      (let T := tab n fun i j =>
          a * ent (n+1) A (i+1) (j+1) - ent (n+1) A (i+1) 0 * ent (n+1) A (j+1) 0
       allTo n (fun i => allTo n fun j => decide (ent n T i j % prev = 0)) &&
         pdA n a (tab n fun i j => ent n T i j / prev))

/-- `floor(2^40 (G / den + sum_l mu_l N_l)) - sh I`, with `mu_l = m_l / 2^20`. -/
def roundM (sh : Int) (den : Int) (G : Nat → Nat → Int) (m : Nat → Int) (p q : Nat) : Int :=
  (2 ^ 40 * G p q) / den + 2 ^ 19 * kmat m p q - (if p = q then sh else 0)

/-- The test of one control matrix: the rounded matrix minus `sh I` is positive definite.
The value `sh = 16` gives the margin `2^-38` (`marginB_sound`). -/
def marginB (sh : Int) (den : Int) (G : Nat → Nat → Int) (m : Nat → Int) : Bool :=
  pdA 12 1 (tab 12 (roundM sh den G m))

def mvec (v : Array Int) : Nat → Int := fun l => v.getD l 0

/-- Test the matrices `t, t+1, ...` with the current multipliers; when one fails, take the
next vector of the list. -/
def ctrlLoop (test : Nat → Array Int → Bool) : Nat → Nat → Array Int → List (Array Int) → Bool
  | 0, _, _, _ => true
  | k+1, t, cur, rest =>
    if test t cur then ctrlLoop test k (t+1) cur rest
    else match rest with
      | [] => false
      | v :: rest' => test t v && ctrlLoop test k (t+1) v rest'

/-! ### Control matrices from the values at the nodes -/

/-- An inverse matrix with integer entries `W / w`. -/
structure Inv where
  w : Int
  W : Array (Array Int)
deriving Inhabited

/-- Inverse of an `n x n` matrix by elimination. -/
def invQ (n : Nat) (V : Array (Array Q)) : Array (Array Q) := Id.run do
  let mut A : Array (Array Q) := (Array.range n).map fun k =>
    (V.getD k #[]) ++ (Array.range n).map fun j => if k = j then (1 : Q) else 0
  for c in [0:n] do
    let mut p := c
    for r in [c:n] do
      if ((A.getD r #[]).getD c 0).num ≠ 0 then
        p := r
        break
    let rowp := A.getD p #[]
    let rowc := A.getD c #[]
    A := (A.set! c rowp).set! p rowc
    let x := rowp.getD c 0
    let nr := rowp.map (· / x)
    A := A.set! c nr
    for r in [0:n] do
      if r ≠ c then
        let old := A.getD r #[]
        let f := old.getD c 0
        if f.num ≠ 0 then
          A := A.set! r ((Array.range (2*n)).map fun t => old.getD t 0 - f * nr.getD t 0)
  return A.map fun r => r.extract n (2*n)

/-- Inverse of the matrix `V[k][i] = B_i^n(k / s)`. -/
def mkInv (s n : Nat) : Inv :=
  let V := (Array.range (n+1)).map fun k =>
    (Array.range (n+1)).map fun i => Q.mk' (bw s n i k) (s ^ n)
  let R := invQ (n+1) V
  let w : Nat := R.foldl (fun a r => r.foldl (fun a x => Nat.lcm a x.den) a) 1
  ⟨(w : Int), R.map fun r => r.map fun x => x.num * ((w / x.den : Nat) : Int)⟩

/-- The pairs `(p, q)` with `p ≤ q < 12` in the order of `tri`. -/
def triIdx : Array (Nat × Nat) := Id.run do
  let mut a : Array (Nat × Nat) := #[]
  for p in [0:12] do
    for q in [p:12] do
      a := a.push (p, q)
  return a

/-- The control matrices that take the values `E` at the nodes. -/
def mkNet (E : Array Mat) (n1 n2 : Nat) (I1 I2 : Inv) : Net :=
  let L : Nat := E.foldl
    (fun a m => triIdx.foldl (fun a pq => Nat.lcm a (m.getD (12*pq.1+pq.2) 0).den) a) 1
  let Ei : Array (Array Int) := E.map fun m => triIdx.map fun pq =>
    let x := m.getD (12*pq.1+pq.2) 0
    x.num * ((L / x.den : Nat) : Int)
  let H := (Array.range ((n1+1)*(n2+1))).map fun idx =>
    let k := idx / (n2+1)
    let j := idx % (n2+1)
    lin 78 (n2+1) (fun l => (I2.W.getD j #[]).getD l 0) (fun l => Ei.getD (k*(n2+1)+l) #[])
  let g := (Array.range ((n1+1)*(n2+1))).map fun idx =>
    let i := idx / (n2+1)
    let j := idx % (n2+1)
    lin 78 (n1+1) (fun k => (I1.W.getD i #[]).getD k 0) (fun k => H.getD (k*(n2+1)+j) #[])
  ⟨(L : Int) * I1.w * I2.w, g⟩

/-- The test of `NodeAgree`. -/
def agreeB (E : Array Mat) (N : Net) (n1 n2 : Nat) : Bool :=
  let V := N.nodeValues n1 n2
  let s := N.den * 16 ^ (n1+n2)
  allTo (n1+1) fun k => allTo (n2+1) fun l =>
    allTo 12 fun p => allTo 12 fun q =>
      decide (0 < ((E.getD (k*(n2+1)+l) #[]).getD (12*p+q) 0).den) &&
      decide (((E.getD (k*(n2+1)+l) #[]).getD (12*p+q) 0).num * s =
        (V.getD (k*(n2+1)+l) #[]).getD (tri (Nat.min p q) (Nat.max p q)) 0 *
          (((E.getD (k*(n2+1)+l) #[]).getD (12*p+q) 0).den : Int))

/-! ### Boxes -/

/-- The first knot cell that contains `[a, b]`. -/
def findCell (k : Array Q) (a b : Q) : Nat := Id.run do
  for i in [3:k.size - 4] do
    if Q.le (k.getD i 0) a && Q.le b (k.getD (i+1) 0) then return i
  return 0

instance (k : Array Q) (i : Nat) (a b : Q) : Decidable (CellOK k i a b) := by
  unfold CellOK; infer_instance

def zero9 : Array Int := #[0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The test of one net of control matrices. -/
def Ctx.netB (c : Ctx) (sh : Int) (I : Region → Inv × Inv) (B : Box) (i1 i2 : Nat) (reg : Region)
    (upper : Bool) (ms : List (Array Int)) : Bool :=
  let E := c.nodes B i1 i2 reg upper
  let N := mkNet E reg.deg1 reg.deg2 (I reg).1 (I reg).2
  decide (0 < N.den) && agreeB E N reg.deg1 reg.deg2 &&
    ctrlLoop (fun t v => marginB sh N.den (N.at t) (mvec v)) ((reg.deg1+1)*(reg.deg2+1)) 0 zero9 ms

instance (B : Box) : Decidable B.Pos := by unfold Box.Pos; infer_instance

/-- The test of one box; `ms` holds one list of multiplier vectors for each net. -/
def Ctx.leafB (c : Ctx) (sh : Int) (I : Region → Inv × Inv) (B : Box)
    (ms : List (List (Array Int))) : Bool :=
  let i1 := findCell c.k1 B.a1 B.b1
  let i2 := findCell c.k2 B.a2 B.b2
  let o := if Q.lt kappa B.rlo then 0 else 2
  decide B.Pos && Q.le B.a1 B.b1 && Q.le B.a2 B.b2 &&
  decide (CellOK c.k1 i1 B.a1 B.b1) && decide (CellOK c.k2 i2 B.a2 B.b2) &&
  (Q.le B.b1 (-c.s.dm) || Q.le (-c.s.dm) B.a1) &&
  (Q.lt kappa B.rlo ||
    (c.netB sh I B i1 i2 .inside false (ms.getD 0 []) &&
     c.netB sh I B i1 i2 .inside true (ms.getD 1 []))) &&
  (Q.lt B.rhi kappa ||
    (c.netB sh I B i1 i2 .outside false (ms.getD o []) &&
     c.netB sh I B i1 i2 .outside true (ms.getD (o+1) [])))

/-- A tree of halvings with data at the leaves. -/
inductive Tree (α : Type) where
  | leaf (a : α)
  | split (dir : Bool) (l r : Tree α)

instance [Inhabited α] : Inhabited (Tree α) := ⟨.leaf default⟩

def treeB (leaf : Box → α → Bool) : Box → Tree α → Bool
  | B, .leaf a => leaf B a
  | B, .split d l r => treeB leaf (B.halves d).1 l && treeB leaf (B.halves d).2 r

/-- `p 0 && ... && p (n-1)`, the values computed by parallel tasks. -/
def parAll (n : Nat) (p : Nat → Bool) : Bool :=
  ((List.range n).map fun i => Task.spawn fun _ => p i).all Task.get

/-- One tree for every rectangle of the grid `c1 x c2`; rectangle `(i, j)` has the number
`i (c2.size - 1) + j`. -/
def gridB [Inhabited α] (leaf : Box → α → Bool) (c1 c2 : Array Q) (trees : Array (Tree α)) : Bool :=
  parAll ((c1.size - 1) * (c2.size - 1)) fun idx =>
    treeB leaf ⟨c1.getD (idx / (c2.size - 1)) 0, c1.getD (idx / (c2.size - 1) + 1) 0,
                c2.getD (idx % (c2.size - 1)) 0, c2.getD (idx % (c2.size - 1) + 1) 0⟩
      (trees.getD idx default)

/-! ### The mediator -/

instance (E : Array (Array Q)) (N : Net) : Decidable (WallAgree E N) := by
  unfold WallAgree; infer_instance

instance (N : Net) : Decidable (WallPos N) := by
  unfold WallPos; infer_instance

/-- The bicubic coefficients of the four functions from their values at the 16 nodes. -/
def mkWallNet (E : Array (Array Q)) (I : Inv) : Net :=
  let L : Nat := E.foldl (fun a m => m.foldl (fun a x => Nat.lcm a x.den) a) 1
  let Ei : Array (Array Int) := E.map fun m => m.map fun x => x.num * ((L / x.den : Nat) : Int)
  let H := (Array.range 16).map fun idx =>
    let k := idx / 4
    let j := idx % 4
    lin 4 4 (fun l => (I.W.getD j #[]).getD l 0) (fun l => Ei.getD (k*4+l) #[])
  let g := (Array.range 16).map fun idx =>
    let i := idx / 4
    let j := idx % 4
    lin 4 4 (fun k => (I.W.getD i #[]).getD k 0) (fun k => H.getD (k*4+j) #[])
  ⟨(L : Int) * I.w * I.w, g⟩

def Ctx.wallB (c : Ctx) (I : Inv) (B : Box) (_ : Unit) : Bool :=
  let i1 := findCell c.k1 B.a1 B.b1
  let i2 := findCell c.k2 B.a2 B.b2
  let l0 := findCell c.k0 B.a2 B.b2
  let E := c.wallNodes B i1 i2 l0
  let N := mkWallNet E I
  decide B.Pos && Q.le B.a1 B.b1 && Q.le B.a2 B.b2 &&
  decide (CellOK c.k1 i1 B.a1 B.b1) && decide (CellOK c.k2 i2 B.a2 B.b2) &&
  decide (CellOK c.k0 l0 B.a2 B.b2) &&
  decide (0 < N.den) && decide (WallAgree E N) && decide (WallPos N)

/-! ### The unbounded region -/

def farL : Nat := farF.foldl (fun a x => Nat.lcm a x.den) 1

def farG (p q : Nat) : Int :=
  let x := farF.getD (12 * Nat.min p q + Nat.max p q) 0
  x.num * ((farL / x.den : Nat) : Int)

instance (den : Int) (G : Nat → Nat → Int) : Decidable (FarAgree den G) := by
  unfold FarAgree; infer_instance

/-- The test of `FarOK` with the multipliers `m`. -/
def farB (sh : Int) (m : Array Int) : Bool :=
  decide (0 < (farL : Int)) && decide (FarAgree (farL : Int) farG) &&
  marginB sh (farL : Int) farG (mvec m)

/-! ### One file -/

/-- The hints for one file: the cut points in `z1`, one tree for every start box, the same
for the strip at the mediator, and the multipliers of the unbounded region. -/
structure Hints where
  cuts : Array Q
  cells : Array (Tree (List (List (Array Int))))
  wallcuts : Array Q
  wall : Array (Tree Unit)
  far : Array Int
deriving Inhabited

namespace Slab

instance (a : Array Q) : Decidable (Increasing a) := by unfold Increasing; infer_instance
instance (s : Slab) : Decidable s.DensOK := by unfold DensOK; infer_instance
instance (s : Slab) : Decidable s.SizesOK := by unfold SizesOK; infer_instance
instance (s : Slab) : Decidable s.ConstsOK := by unfold ConstsOK; infer_instance
instance (s : Slab) : Decidable s.GridOK := by unfold GridOK; infer_instance
instance (s : Slab) : Decidable s.ParityOK := by unfold ParityOK; infer_instance
instance (s : Slab) : Decidable s.EdgeOK := by unfold EdgeOK; infer_instance

/-- The grid of start boxes begins and ends where the statement does, and every start box passes. -/
def coverB (s : Slab) (sh : Int) (I : Region → Inv × Inv) (h : Hints) : Bool :=
  decide (2 ≤ h.cuts.size) && decide (2 ≤ s.b2.size) &&
  decide (h.cuts.getD 0 0 = -s.dp) && decide (h.cuts.getD (h.cuts.size - 1) 0 = X) &&
  decide (s.b2.getD 0 0 = 0) && decide (s.b2.getD (s.b2.size - 1) 0 = X) &&
  gridB (s.ctx.leafB sh I) h.cuts s.b2 h.cells

def wallCoverB (s : Slab) (I : Inv) (h : Hints) : Bool :=
  decide (2 ≤ h.wallcuts.size) && decide (2 ≤ s.b2.size) &&
  decide (h.wallcuts.getD 0 0 = -s.dp) &&
  decide (h.wallcuts.getD (h.wallcuts.size - 1) 0 = -s.dm) &&
  decide (s.b2.getD 0 0 = 0) && decide (s.b2.getD (s.b2.size - 1) 0 = X) &&
  gridB (s.ctx.wallB I) h.wallcuts s.b2 h.wall

def inv10 : Inv := mkInv 16 10
def inv9 : Inv := mkInv 16 9
def inv6 : Inv := mkInv 16 6
def inv5 : Inv := mkInv 16 5
def inv3 : Inv := mkInv 4 3

def invs : Region → Inv × Inv
  | .inside => (inv10, inv9)
  | .outside => (inv6, inv5)

/-- The test of one file, with the shift `sh` in the test of the control matrices. -/
def checkWith (s : Slab) (sh : Int) (h : Hints) : Bool :=
  decide s.DensOK && decide s.SizesOK && decide s.ConstsOK && decide s.GridOK &&
  decide s.ParityOK && decide s.EdgeOK && s.coverB sh invs h && s.wallCoverB inv3 h

/-- The test of one file (margin `2^-38`). -/
def check (s : Slab) (h : Hints) : Bool := s.checkWith 16 h

end Slab

def Joined.dec : (l : List Slab) → (a b : Q) → Decidable (Joined l a b)
  | [], a, b => inferInstanceAs (Decidable (Q.eq a b = true))
  | s :: r, a, b =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (Q.eq s.dm a = true))) (Joined.dec r s.dp b)

instance (l : List Slab) (a b : Q) : Decidable (Joined l a b) := Joined.dec l a b

instance : Decidable WallOutside := by unfold WallOutside; infer_instance

end Payne
