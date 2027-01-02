# Lean 4 check of the finite statements behind Theorem 5

Part of [`payne/`](../README.md).

Theorem 5 of the paper is proved with a computer. Section 4.3 of the paper reduces the
theorem to finitely many statements about rational matrices, for twelve files of
coefficients that belong to twelve intervals of the parameter `d sqrt(Lambda_2)`. This
package writes these finite statements in Lean 4 and proves them for the twelve files.

Lean does not prove Theorem 5 or the main theorem of the paper. The step from the finite
statements to Theorem 5 is the written proof of the paper.

The package needs Lean 4.19.0 and no other library.

## What is proved

| Statement | File | Content |
|---|---|---|
| `Payne.Slab.Certified s e` | `Payne/Defs.lean` | Definition: the finite statements for one file `s` with the margin `2^-e`. The eight parts are listed below. |
| `Payne.FarOK e` | `Payne/Defs.lean` | Definition: the matrix of the unbounded region (at `V = 1/kappa`) plus a combination of the nine forms `N_l` is at least `2^-e I`. |
| `Payne.WallOutside` | `Payne/Defs.lean` | Definition: `X^2 >= kappa`, and the mediator coefficients outside the rectangle are `a11 = a22 = a00 = 1/64 > 0` and `a02 = 0`. |
| `Payne.Joined l a b` | `Payne/Defs.lean` | Definition: the intervals of the files in the list `l` join to `[a, b]`. |
| `Payne.Slab.check_sound`, `Payne.farB_sound` | `Payne/Sound.lean` | For every file, a passed test implies `Certified 38`; a passed test of the unbounded region implies `FarOK 38`. Checked by the Lean kernel, without `native_decide`. |
| `Payne.Data.slab00_certified` to `slab11_certified` | `Slabs/S00.lean` to `S11.lean` | Each of the twelve files satisfies `Certified 38`, and its text has the stated number of bytes. |
| `Payne.Data.finite_statements_of_theorem5` | `Slabs/Main.lean` | The main theorem of the package: the twelve intervals are those of Table 2 of the paper, they join to `[0, 25/8]`, every file satisfies `Certified 38`, `FarOK 38` and `WallOutside` hold, and the twelve texts have 37652, 41048, 44495, 44508, 44666, 47878, 47871, 60800, 57355, 57606, 57677 and 61565 bytes. |
| `Payne.Data.control_*` (ten theorems) | `Controls.lean` | The test rejects ten altered inputs. |

`Certified s e` has eight parts.

1. Every number of the file is a fraction with a positive denominator.
2. The arrays have the sizes of Table A1 of the paper.
3. The constants are those of the paper: `kappa = 73/4`, the profile `h`, the factor 2 of
   `w`, and the five constants outside the rectangle.
4. The break points: `0 <= d_- < d_+`, both lists increase, the list in `z1` starts at `-d_+`
   or to the left of it, the list in `z2` starts at 0, and both end at `X = 37/8`.
5. The coefficients have the parity of their function under `z2 -> -z2`.
6. The coefficients on the edges `z1 = X` and `z2 = X` are the constants of the paper, and
   `Upsilon(X) = 0`.
7. There is a finite list of boxes with rational corners such that every rational point of
   `[-d_+, X] x [0, X]` lies in one of them, and every box passes. A box passes if it lies in
   one cell of the splines and on one side of `z1 = -d_-`, and if the following holds for the
   formulas of `xi <= 1` (unless the box lies outside the circle `r^2 = kappa`), for the
   formulas of `xi >= 1` (unless it lies inside), and for both ends of `delta`. There is a
   Bernstein form with integer matrices and a common denominator that equals the matrix `F`
   of the paper at the nodes `k/16` of the box (all 144 entries), and for each of its control
   matrices `G` there are multipliers `mu_l = m_l / 2^20` with
   `x^T (G + sum_l mu_l N_l) x >= 2^-e |x|^2` for all integer vectors `x`.
8. There is a finite list of boxes of the same kind that covers the rational points of the
   strip `[-d_+, -d_-] x [0, X]`, and on every box the control values of the mediator
   coefficients satisfy `a11 > 0`, `a22 > 0`, `a00 + Upsilon' > 0` and
   `(a02 + Upsilon)^2 < a22 (a00 + Upsilon')`.

The evaluation of the test on the data uses `native_decide`, that is, compiled code. The
step from a passed test to the statement is an ordinary proof that the kernel checks.

## What is not proved here

- Theorem 5, the main theorem and every other statement of the paper.
- The derivation of the matrix condition from the eigenvalue problem (Sections 4.1, 4.2 and
  4.4 of the paper).
- The arguments of Section 4.3 that lead from the finite statements to all points and all
  `d`: the degree bounds that turn agreement at the nodes into an identity of polynomials,
  the property that a Bernstein form lies in the convex hull of its control matrices, the
  interpolation between the two ends of `delta`, the chord that replaces `1/r^2`, the
  reflection to `z2 < 0`, the step from `V = 1/kappa` to the whole unbounded region, and the
  passage from rational points and integer vectors to real ones.
- The properties of the profile `h` that the paper uses.
- The equality of the embedded texts with the original data files. A Python program checks
  it (below).
- Theorem 7 (Bessel functions, a different certificate). It has no Lean check.

## What has to be trusted

- The Lean kernel. For the theorems that evaluate data, also the Lean compiler, its runtime
  and the C compiler: these theorems depend on the axiom `Lean.ofReduceBool`
  (`verification/audit.txt`).
- The definitions: `Payne/Rat.lean` (rational numbers), `Payne/Defs.lean` (the statement),
  the three functions `sumTo`, `qf` and `normSq` of `Payne/IntForm.lean`, and the reader
  `Slab.ofJson` of `Payne/Json.lean`. A reader who wants to know what was proved reads these.
- That the texts in `data/slabs/` hold the numbers of the original files
  `../certificate/slabs/*.npz`. `tools/npz2json.py` writes the texts, and `tools/agree.py`
  compares what Lean decodes from them with what Python reads from the `.npz` files (68,272
  numbers, all equal). The byte sizes are part of the main theorem, and
  `verification/data.txt` lists the SHA-256 of every data file.

Not trusted: the test (`Payne/Check.lean`), the hints in `data/boxes/` (halvings and
multipliers, found by `tools/export_boxes.py` from the Python programs) and their reader.
Lean tests every box again, and a wrong hint can only make the test fail.

## How to check it

Run the commands in this folder. The times are those of one desktop computer with
`LEAN_NUM_THREADS=8`.

| Command | Time | Result |
|---|---|---|
| `lake build` | 4.5 min | `Build completed successfully.` The library, the twelve files, the main theorem and the controls. |
| `lake build Audit` | 1 s | The axioms of 49 theorems. None is `sorryAx`. |
| `lake build Refused` | 1 s | Has to fail with three errors: a sharper margin, a longer range of `d`, and a sharper margin in the unbounded region are false. |
| `lake build payne_dump` | 2 s | A program that prints what Lean decodes and computes. |
| `python -B tools/agree.py ../certificate` | 15 s | `RESULT: ALL AGREE` |
| `python -B tools/agree.py ../certificate control` | 10 s | `CONTROL: all four comparisons report DIFFER, as they must`, exit code 1 |
| `.lake/build/bin/payne_dump check 0` | 10 s | `file 0: check = true` (the test of one file as a program; 0 to 11) |

`tools/agree.py` needs the Python packages of `../certificate`. The logs of a clean rebuild
are in `verification/`.

## Agreement with the Python programs

`tools/agree.py` compares Lean with the programs of `../certificate` on the same numbers:
every number of the twelve files, the number of boxes of each file, the smallest control
value of `a11` on the strip (as exact fractions), the 144 entries of the matrix of the
unbounded region, and all 71,136 entries of the control matrices of six sample boxes.

| File | Interval of `d sqrt(Lambda_2)` | Boxes | Control matrices | Boxes on the strip |
|---|---|---|---|---|
| 1 | [0, 1/2] | 80 | 17,396 | 27 |
| 2 | [1/2, 1] | 88 | 19,240 | 28 |
| 3 | [1, 3/2] | 102 | 22,488 | 30 |
| 4 | [3/2, 15/8] | 115 | 25,956 | 24 |
| 5 | [15/8, 17/8] | 148 | 32,860 | 15 |
| 6 | [17/8, 19/8] | 181 | 40,016 | 12 |
| 7 | [19/8, 21/8] | 219 | 48,596 | 14 |
| 8 | [21/8, 45/16] | 287 | 63,128 | 19 |
| 9 | [45/16, 47/16] | 311 | 68,324 | 21 |
| 10 | [47/16, 3] | 345 | 75,940 | 18 |
| 11 | [3, 49/16] | 422 | 91,772 | 18 |
| 12 | [49/16, 25/8] | 540 | 118,444 | 22 |
| Total | [0, 25/8] | 2,838 | 624,160 | 248 |

The boxes are those of the Python programs. The control matrices are those of the boxes in
the table. The first Python program reports a larger number, as it also counts the matrices
of boxes that it rejected and halved.

The Lean statement differs from the Python programs in these points.

| Point | Python | Lean |
|---|---|---|
| Interval | `d_- <= d_+` | `d_- < d_+` |
| Constants (`kappa`, profile, factor 2, constants outside, end of the break points) | read from the file | fixed to the numbers of the paper, and the file has to agree |
| Covering | the areas of the boxes add up to the area of the rectangle | every point lies in a box |
| Nodes | `k/n` | `k/16` |
| Margin | `10^-7` (`ivcheck.py`); matrix rounded to `2^-40`, minus `2^-36 I` (`exactcheck.py`) | matrix rounded down to `2^-40`, minus `2^-36 I`; the statement has the margin `2^-38` |
| Joining of the intervals | union of the intervals after a comparison of the hashes and logs | exact chain of end points |

## Review of the statement

A separate AI model compared the definitions with the paper, without checking the proofs.
It found one defect. The first version of the statement did not require positive
denominators, and the "box" with the four corners `0/0` contains every pair of numbers when
numbers are compared by cross-multiplication. With this box the reviewer proved the first
version of `Certified` for an altered file for which the matrix condition of the paper
fails. The tests of the twelve files were not affected, as they use the boxes of the hints.
The statement now requires positive denominators for the corners of every box (`Box.Pos`)
and for every number of a file (`DensOK`), and the two constructions of the reviewer are
the controls 9 and 10. The twelve files and the main theorem were rebuilt after this change.

## Files

| File | Content |
|---|---|
| `Payne/Rat.lean` | Rational numbers. |
| `Payne/IntForm.lean` | Integer quadratic forms and the lemma on positive leading minors. |
| `Payne/Defs.lean` | The definitions and the statement `Slab.Certified`. |
| `Payne/Json.lean` | The readers of the data files and of the hints. |
| `Payne/Check.lean` | The test. |
| `Payne/Sound.lean` | The proofs that a passed test implies the statement. |
| `Slabs/D00.lean` to `D11.lean`, `Slabs/Data.lean` | The twelve files as embedded texts. |
| `Slabs/S00.lean` to `S11.lean`, `Slabs/Main.lean` | The theorems on the twelve files and the main theorem. |
| `Controls.lean`, `Refused.lean` | The controls, and three false statements that Lean refuses. |
| `Audit.lean` | Prints the axioms. |
| `Dump.lean` | The program `payne_dump`. |
| `data/slabs/`, `data/boxes/` | The twelve files as JSON texts, and the hints. |
| `tools/npz2json.py` | Writes `data/slabs/` from the `.npz` files. |
| `tools/export_boxes.py` | Writes the hints of one file. |
| `tools/gen_slabs.py` | Writes the files of `Slabs/`. |
| `tools/agree.py` | The comparison with the Python programs. |
| `verification/` | Logs of a clean rebuild: `build.txt`, `audit.txt`, `controls.txt`, `refused.txt`, `agree.txt`, `replay.txt`, and `data.txt` (byte size and SHA-256 of the data files). |
