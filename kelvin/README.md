# Bounds for Kelvin's partition problem: certificates, programs and a Lean 4 check

Part of [Vibe Mathing](../README.md).

Kelvin's problem asks for the partition of space into cells of unit volume with the least
average surface area. Write `S` for the average perimeter of the cells of a partition (a wall
counts for both of its cells) and `S*` for the infimum of `S`. The problem is open. This
folder holds the certificates and programs behind three bounds, which give

```text
5.164472 < S* <= 5.288341397062
```

It does not decide whether the Weaire–Phelan foam is optimal.

> Preprint (1 January 2027): [`paper/Kelvin_preprint_2027-01-01.pdf`](paper/Kelvin_preprint_2027-01-01.pdf).
> Its Appendix (Section S5) lists the files of this folder and the commands that repeat each check.

## Results and how each is checked

| Result | Statement | Check | Folder |
|---|---|---|---|
| Theorem 1 | If the translates of a measurable set `D` by a lattice of covolume one tile space, then `P(D) >= 5.289`. | Exact rational certificate (305 wall certificates, 18,405,372 vertex checks) and two separately written Python programs. | `lattice/` |
| Theorem 2 | There is a partition of space into bounded polyhedral cells of volume one, periodic under `2Z^3` with eight cells per period, whose average perimeter is at most `5.288341397062`. | Exact integer certificate (139,848 vertices, 282,624 triangles). Two Python programs, and a Lean 4 proof of the four integer statements on which the written proof rests. | `mesh/`, `lean/` |
| Corollary 1 | A partition formed by the lattice translates of one cell is not a minimizer of Kelvin's problem. | Follows from Theorems 1 and 2. | |
| Theorem 3 | There is a constant `c0 > 5.164472` with `S >= c0` for all partitions into cells of volume at most one. | Ball arithmetic (python-flint). Two programs for the final quotient; the cover for one inequality has one implementation. | `floor/` |

The level of verification differs between the results. Lean proves the four integer
statements of the certificate of Theorem 2, and the step from these statements to the theorem
is a written proof. Theorems 1 and 3 are checked by Python programs and have no Lean check.
[`lean/README.md`](lean/README.md) states what is and what is not proved in Lean.

## How to check

The programs in `lattice/` and `mesh/` need Python 3 and its standard library. The programs in
`floor/` also need python-flint (version 0.9.0 was used). The folder `lean/` needs Lean 4.19.0
and no other library. The times are those of one desktop computer. Run each command inside
its folder.

| Folder | Command | Time | The output contains |
|---|---|---|---|
| `lattice/` | `python -B verify.py` | 10 s | `Verified P >= 5289 / 1000` |
| `lattice/` | `python -B recheck.py` | 19 s | `Verified exact leaf inequalities at 5289 / 1000` |
| `mesh/` | `python -B wp-check.py wp-mesh-5.json 5.2883414` | 8 s | `S <= 5.288341397062` |
| `mesh/` | `python -B mesh-recheck.py wp-mesh-5.json 300` | 18 s | `S in [5.28834139706193, 5.28834139706194]` |
| `lean/` | `lake build` | 80 s | `Build completed successfully.` |
| `floor/` | `python -B 035-check.py --only cover --threads 1` | 180 s | `ALL CHECKS PASSED (cover)` |
| `floor/` | `python -B floor_flat.py --tail --target 5.164472` | 83 s | `VERIFIED: V > 5.164472 * D` |
| `floor/independent/` | `python -B tail_check.py --budget 1/10000000000` | 20 s | exit code 0 |

The folder `figure3/` and the program `floor/floor_limits.py` produce a figure and the limits
of the method. The proofs of the theorems do not use them.

## Files

`SHA256SUMS.txt` lists the SHA-256 of the 40 files in the folders. The preprint in `paper/` is
not in this list. To compare:

```text
sha256sum -c SHA256SUMS.txt
```

## How this was made

The programs, the certificates and the Lean files were written with AI models (Claude and GPT)
under the author's direction. The preprint describes their roles in its Declaration of
generative AI use.

## License

The files are released under the Apache License 2.0. See [`LICENSE`](../LICENSE). The preprint in
`paper/` is not covered by this license, and its copyright stays with the author.
