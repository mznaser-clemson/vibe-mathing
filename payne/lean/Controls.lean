/-
Controls: inputs that the test has to reject.

Every theorem here states that `check` (or a part of it) returns `false` on an altered input.
They are evaluated by compiled code (`native_decide`).  A rejection shows that the test
depends on the altered item; it is a statement about this test with these hints, and not a
proof that the altered statement is false.
-/
import Slabs.Main

namespace Payne.Data

/-- The hints of a tree without the multipliers. -/
def noMult : Tree (List (List (Array Int))) → Tree (List (List (Array Int)))
  | .leaf _ => .leaf []
  | .split d l r => .split d (noMult l) (noMult r)

/-- The file with the coefficient `C[f, i, j]` replaced by `v`. -/
def alterC (s : Slab) (f i j : Nat) (v : Q) : Slab :=
  { s with C := s.C.modify f fun a => a.modify i fun r => r.set! j v }

/-- 1. Without the multipliers `mu` the first file is rejected. -/
theorem control_no_multipliers :
    slab00.check { hints00 with cells := hints00.cells.map noMult } = false := by native_decide

/-- 2. With the margin `2^-2 - 12 * 2^-40` in place of `2^-38` the first file is rejected. -/
theorem control_margin : slab00.checkWith (2 ^ 38) hints00 = false := by native_decide

/-- 3. One coefficient of `S00` changed to `-1` (index 9 in `z2` is its own mirror image, so
parity and the edge values still hold): rejected by the matrix test. -/
theorem control_coefficient :
    (decide (alterC slab00 0 4 9 (-1)).ParityOK && decide (alterC slab00 0 4 9 (-1)).EdgeOK &&
      !((alterC slab00 0 4 9 (-1)).check hints00)) = true := by native_decide

/-- 4. One coefficient changed without its mirror image: rejected by parity. -/
theorem control_parity : decide (alterC slab00 2 4 3 1).ParityOK = false := by native_decide

/-- 5. The first file claimed for `d sqrt(Lambda_2)` up to `9/16` in place of `1/2` (the first
cut point moved with it): rejected. -/
theorem control_interval :
    ({ slab00 with dp := ⟨9, 16⟩ } : Slab).check
      { hints00 with cuts := hints00.cuts.set! 0 ⟨-9, 16⟩,
                     wallcuts := hints00.wallcuts.set! 0 ⟨-9, 16⟩ } = false := by native_decide

/-- 6. The mediator: the test of the strip passes for the first file and rejects the file with
one coefficient of `a11` changed to `-1`. -/
theorem control_wall :
    (slab00.wallCoverB Slab.inv3 hints00 &&
      !((alterC slab00 9 1 9 (-1)).wallCoverB Slab.inv3 hints00)) = true := by native_decide

/-- 7. The unbounded region: rejected without multipliers, and with the larger margin. -/
theorem control_far : (farB 16 zero9 || farB (2 ^ 38) farMult) = false := by native_decide

/-- 8. The intervals do not join to `[0, 51/16]`, and they do not join to `[0, 25/8]` when
one file is left out. -/
theorem control_chain :
    (decide (Joined slabs 0 ⟨51, 16⟩) || decide (Joined (slabs.eraseIdx 5) 0 ⟨25, 8⟩)) = false := by
  native_decide

/-- The "box" whose four coordinates are `0/0`.  Under comparison by cross-multiplication it
contains every pair. -/
def zeroBox : Box := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The first file with one coefficient of `S00` replaced by `-100` (the referee's file). -/
def escSlab : Slab := alterC slab00 0 8 9 (-100)

/-- 9. The construction of the referee.  All nodes of `zeroBox` are the one point `(0, 0)`, and
its two nets pass for the altered file `escSlab` with one multiplier.  Without the condition
`Box.Pos` this box alone would give both covers.  With it: the statement excludes the box, the
tests of a box and of the strip reject it, and the test of the file rejects `escSlab`. -/
theorem control_zero_box :
    (escSlab.ctx.netB 16 Slab.invs zeroBox 4 11 .inside false [#[-5769, 0, 0, 0, 0, 0, 0, 0, 0]] &&
     escSlab.ctx.netB 16 Slab.invs zeroBox 4 11 .inside true [#[-5769, 0, 0, 0, 0, 0, 0, 0, 0]] &&
     !decide zeroBox.Pos &&
     !(escSlab.ctx.leafB 16 Slab.invs zeroBox
        [[#[-5769, 0, 0, 0, 0, 0, 0, 0, 0]], [#[-5769, 0, 0, 0, 0, 0, 0, 0, 0]]]) &&
     !(escSlab.ctx.wallB Slab.inv3 zeroBox ()) &&
     !(escSlab.check hints00)) = true := by native_decide

/-- The first file with `a11` at the corner `(X, X)` and its mirror image replaced by `0/0`. -/
def zeroDen : Slab :=
  { slab00 with C := slab00.C.modify 9 fun a => a.modify 11 fun r =>
      (r.set! 18 ⟨0, 0⟩).set! 0 ⟨0, 0⟩ }

/-- 10. A coefficient `0/0` passes the equalities of the sizes, constants, break points, parity
and edge values, which are tested by cross-multiplication.  The condition `DensOK` rejects the
file, and so does the test. -/
theorem control_zero_denominator :
    (decide zeroDen.SizesOK && decide zeroDen.ConstsOK && decide zeroDen.GridOK &&
     decide zeroDen.ParityOK && decide zeroDen.EdgeOK &&
     !decide zeroDen.DensOK && !(zeroDen.check hints00)) = true := by native_decide

end Payne.Data
