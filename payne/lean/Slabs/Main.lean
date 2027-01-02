/-
The statement for the twelve files together.

Written by tools/gen_slabs.py.
-/
import Slabs.S11

namespace Payne.Data

/-- The twelve files of coefficients, in the order of Table 2 of the paper. -/
def slabs : List Slab :=
  [slab00, slab01, slab02, slab03, slab04, slab05, slab06, slab07, slab08, slab09, slab10, slab11]

/-- Their texts. -/
def texts : List String :=
  [text00, text01, text02, text03, text04, text05, text06, text07, text08, text09, text10, text11]

/-- The multipliers `m` (`mu_l = m_l / 2^20`) for the matrix of the unbounded region. -/
def farMult : Array Int := #[859914, 0, 0, 0, 860798, 1147, 0, -674, -44224]

/-- The matrix of the unbounded region passes the test (`native_decide`). -/
theorem far_tested : farB 16 farMult = true := by native_decide

/-- The intervals, their joining and the byte sizes, evaluated on the embedded texts
(`native_decide`). -/
theorem data_tested :
    (decide (slabs.map (fun s => (s.dm, s.dp)) = [(0, ⟨1, 2⟩), (⟨1, 2⟩, 1), (1, ⟨3, 2⟩), (⟨3, 2⟩, ⟨15, 8⟩), (⟨15, 8⟩, ⟨17, 8⟩), (⟨17, 8⟩, ⟨19, 8⟩), (⟨19, 8⟩, ⟨21, 8⟩), (⟨21, 8⟩, ⟨45, 16⟩), (⟨45, 16⟩, ⟨47, 16⟩), (⟨47, 16⟩, 3), (3, ⟨49, 16⟩), (⟨49, 16⟩, ⟨25, 8⟩)]) &&
     decide (Joined slabs 0 ⟨25, 8⟩) &&
     decide (texts.map String.utf8ByteSize = [37652, 41048, 44495, 44508, 44666, 47878, 47871, 60800, 57355, 57606, 57677, 61565])) = true := by
  native_decide

/-- **The finite statements of Section 4.3 of the paper, for the data of Theorem 5.**

The twelve files cover the intervals of `d sqrt(Lambda_2)` listed here, which join to
`[0, 25/8]`.  Every file satisfies `Slab.Certified 38`: the conditions that hold exactly, the
covering of `[-d_+, X] x [0, X]` by boxes on which all control matrices with their multipliers
are at least `2^-38 I`, and the mediator conditions on the strip.  The matrix of the unbounded
region is at least `2^-38 I`, and the mediator conditions hold outside the rectangle.  The
numbers `kappa = 73/4` and `X = 37/8` are fixed in `Payne/Defs.lean`. -/
theorem finite_statements_of_theorem5 :
    slabs.map (fun s => (s.dm, s.dp)) = [(0, ⟨1, 2⟩), (⟨1, 2⟩, 1), (1, ⟨3, 2⟩), (⟨3, 2⟩, ⟨15, 8⟩), (⟨15, 8⟩, ⟨17, 8⟩), (⟨17, 8⟩, ⟨19, 8⟩), (⟨19, 8⟩, ⟨21, 8⟩), (⟨21, 8⟩, ⟨45, 16⟩), (⟨45, 16⟩, ⟨47, 16⟩), (⟨47, 16⟩, 3), (3, ⟨49, 16⟩), (⟨49, 16⟩, ⟨25, 8⟩)] ∧
    Joined slabs 0 ⟨25, 8⟩ ∧
    (∀ s, s ∈ slabs → s.Certified 38) ∧
    FarOK 38 ∧ WallOutside ∧
    texts.map String.utf8ByteSize = [37652, 41048, 44495, 44508, 44666, 47878, 47871, 60800, 57355, 57606, 57677, 61565] := by
  have h := data_tested
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_, farB_sound _ far_tested, by decide, h.2⟩
  intro s hs
  simp only [slabs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slab00_certified.1
  · exact slab01_certified.1
  · exact slab02_certified.1
  · exact slab03_certified.1
  · exact slab04_certified.1
  · exact slab05_certified.1
  · exact slab06_certified.1
  · exact slab07_certified.1
  · exact slab08_certified.1
  · exact slab09_certified.1
  · exact slab10_certified.1
  · exact slab11_certified.1

end Payne.Data
