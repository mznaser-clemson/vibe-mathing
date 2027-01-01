# Lean 4 check of the mesh certificate (Theorem 2)

This folder checks, in Lean 4, the four integer statements on which the upper bound
`S <= 5.288341397062` rests. It uses Lean 4.19.0 and its core library. Mathlib is not needed.

## What is proved

| Statement | File | Content |
|---|---|---|
| `Kelvin.Mesh.Certified` | `Kelvin/Mesh/Defs.lean` | Definition. For a mesh `M` and a list `r` of area bounds: positive tetrahedra, with opposite orientations in the two cells of a triangle; each directed edge of a cell once and its reverse present; cell volumes exactly one; `r_i / 10^24` larger than twice the area of triangle `i`. These are statements one to three of Section 4 of the paper and the rounding part of statement four. |
| `Kelvin.Mesh.VerticesDistinct` | `Kelvin/Mesh/Defs.lean` | Definition. No two vertices are equal or differ by a period. The edge statements compare vertex references, and under this condition they compare segments in space, as the paper words them. |
| `Kelvin.Mesh.check_sound`, `Kelvin.Mesh.distinctCheck_sound` | `Kelvin/Mesh/Check.lean` | For every mesh, a passed test implies the statement. Checked by the Lean kernel with the axioms `propext`, `Quot.sound` and, for the second, `Classical.choice`. |
| `Kelvin.weaire_phelan_mesh` | `Kelvin/Mesh/WeairePhelan.lean` | The mesh of `../mesh/wp-mesh-5.json` satisfies `Mesh.Certified` and `Mesh.VerticesDistinct`, and the sum of its area bounds divided by `8 * 10^24` is at most `5.288341397062`. Together these are the four statements of Section 4. |
| `Kelvin.wp_size`, `Kelvin.wp_sum` | same | The file has 31,870,809 bytes; the mesh has 139,848 vertices and 282,624 triangles. The sum of the area bounds is `42306731176495501570930128`, the integer that `../mesh/wp-check.py` computes (`area` in `check`). |
| `Kelvin.wp_bound_sharp` | same | The same sum exceeds `5.288341397061 * 8 * 10^24`: the last digit cannot be lowered. |
| `Kelvin.wp_controls` | `Kelvin/Mesh/Controls.lean` | The test rejects eight altered copies of the mesh (a moved vertex, twice; a removed triangle; a repeated triangle; a changed cell; exchanged cells; a shifted corner; a changed unit), and the test for distinct vertices rejects a mesh with a repeated vertex. |

## What is not proved here

- The step from the four statements to Theorem 2. Section 4 of the paper proves by a
  cancellation argument that the tetrahedra fill space without overlap and that the average
  perimeter is at most the number above. That argument is a written proof and is not
  formalized.
- Theorems 1 and 3 of the paper. Their certificates are checked by the Python programs in
  `../lattice` and `../floor`.

## What has to be trusted

- `wp_tested` and `wp_controls` are proved with `native_decide`. Compiled Lean code evaluates
  the tests and the kernel accepts the result through the axiom `Lean.ofReduceBool`. This
  trusts the Lean compiler and runtime (including its integer arithmetic) in addition to the
  kernel. All other proofs are checked by the kernel alone.
- The mesh `Kelvin.wp` is the result of the reader in `Kelvin/Mesh/Json.lean`, which calls
  Lean's JSON parser, on the text of `../mesh/wp-mesh-5.json`. The text is included when the
  file is compiled. The parser is opaque to the kernel, so the content of `wp` is also known
  through compiled code. `Dump.lean` and `compare_decoding.py` compare the mesh that Lean
  reads with the mesh that Python reads; they agree on all 422,481 records.
- The definitions in `Kelvin/Mesh/Defs.lean` are what a reader has to read to know what the
  statements say.

## How to check it

Install Lean 4.19.0 (for example with `elan`; the file `lean-toolchain` selects the version).

```text
cd lean
lake build
lake env lean Audit.lean
```

`lake build` compiles all files, including the theorem on the deposited mesh and the
controls, in about 80 s on a desktop computer. `Audit.lean` prints the axioms of each
statement. The expected output is in `verification/`.

Lake does not watch the mesh file. After a change of `../mesh/wp-mesh-5.json`, delete the
folder `.lake` before building. The SHA-256 of the deposited file is
`9277a787311612569162ae0a6fd54a7fa8cd800d8462fadcea45c35394cfb9a2`.

To replay the test on any mesh file, with or without a target:

```text
lake env lean --run Replay.lean ../mesh/wp-mesh-5.json 5.2883414
```

The run takes about 30 s and ends with the lines

```text
CERTIFIED: the statements of Mesh.Certified hold; S <= 5.288341397062
below target 5.2883414
```

With the target `5.28834139` it prints `REJECTED: target not met`.

To compare the mesh that Lean reads with the mesh that Python reads:

```text
lake env lean --run Dump.lean ../mesh/wp-mesh-5.json dump.txt
python -B compare_decoding.py ../mesh/wp-mesh-5.json dump.txt
```

## Differences from the Python checker

`Mesh.check` tests the conditions of `../mesh/wp-check.py`, with three differences. It
requires vertex indices below `2^20` and relative shifts between -8 and 7 (the file uses
shifts from -1 to 1). It receives the area bounds as a list and tests each of them, where
the Python program computes them with an integer square root. It has no target; the bound
is the separate theorem `wp_bound`. The readers also differ on unusual number formats
(Lean accepts `1e0` as an integer and rejects the string `"+0"`), none of which occurs in
the deposited files.

## Files

| File | Content |
|---|---|
| `Kelvin/Mesh/Defs.lean` | Definitions and the statements `Mesh.Certified` and `Mesh.VerticesDistinct`. |
| `Kelvin/Mesh/Check.lean` | The tests and the proofs that a passed test implies the statement. |
| `Kelvin/Mesh/Json.lean` | Reading a mesh file. |
| `Kelvin/Mesh/WeairePhelan.lean` | The theorems on the deposited mesh. |
| `Kelvin/Mesh/Controls.lean` | The controls. |
| `Kelvin.lean` | Imports all of the above. |
| `Audit.lean` | Prints the axioms. |
| `Replay.lean` | Command-line replay on any mesh file. |
| `Dump.lean`, `compare_decoding.py` | Comparison of the two readers. |
| `verification/` | Logs: `build.txt`, `audit.txt`, `replay.txt`, `controls.txt` (nine altered files, Python and Lean verdicts), `refused.txt` (two false statements that Lean refuses), `decoding.txt`. |
