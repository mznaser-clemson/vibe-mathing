# Payne's buckling comparison at index two: data files, programs and a Lean 4 check

Part of [Vibe Mathing](../README.md).

Let `Omega` be an open set of finite area in the plane. Write `lambda_j` for the eigenvalues
of a fixed membrane of this shape (the Dirichlet eigenvalues of the Laplacian) and `Lambda_j`
for the buckling eigenvalues of a clamped plate of the same shape. Payne conjectured that
`lambda_(j+1) <= Lambda_j` for every index `j`. The comparison is known at odd indices. This
folder holds the data files and programs behind a proof at index two:

```text
lambda_3(Omega) <= Lambda_2(Omega)   for every nonempty open planar set of finite area
```

The inequality is strict on connected sets, and the proof also describes the cases of
equality on disconnected sets. Even indices from four on stay open.

> Preprint (1 January 2027): [`paper/Payne_preprint_2027-01-01.pdf`](paper/Payne_preprint_2027-01-01.pdf).
> It is the manuscript that this README and the READMEs of the subfolders refer to. Its Appendix
> (Section A4) lists the data files, the main programs and the commands that repeat the proof of
> the matrix conditions. The commands for all checks are in the section "How to check" below.

## Results and how each is checked

The proof of the main theorem is written in the manuscript. It rests on two theorems that
are proved with a computer. Both say that certain matrices, which do not depend on the
shape, are positive semidefinite.

| Result | Statement | Check | Folder |
|---|---|---|---|
| Main theorem | `lambda_3 <= Lambda_2` on every nonempty open planar set of finite area, with strict inequality on connected sets and a description of the cases of equality. | Written proof (manuscript). It uses Theorems 5 and 7. | |
| Theorem 5 | The intermediate eigenvalue of the proof is below `Lambda_2` when the two centers are close: `d sqrt(Lambda_2) <= 25/8`. | Twelve data files. Three Python programs: floating point with proved rounding bounds, rational numbers, and a separately written program in rational numbers. Two further programs, written with other models, repeat the proof of the matrix condition (`certificate/further/`). A Lean 4 proof of the finite statements to which the written proof reduces the theorem. | `certificate/`, `lean/` |
| Theorem 7 | The same eigenvalue is at most `Lambda_2` when the two centers are far apart: `d sqrt(Lambda_2) >= 3.0317...`. | One data file. Four Python programs in ball arithmetic or in rational numbers and intervals, and tests of exact identities. | `certificate/` |

The level of verification differs between the results. Lean proves the finite statements
behind Theorem 5: for each of the twelve files the conditions that hold exactly, a cover of
the computational rectangle by finitely many boxes on which every control matrix, with
suitable multipliers, is at least `2^-38` times the identity, the conditions at the mediator,
the matrix of the unbounded region, and the joining of the twelve intervals to `[0, 25/8]`.
The step from these statements to Theorem 5 is a written proof. Lean does not prove
Theorem 5 or the main theorem, and Theorem 7 has no Lean check.
[`lean/README.md`](lean/README.md) states what is and what is not proved in Lean and what
has to be trusted.

## How to check

The programs in `certificate/` need Python 3 with the packages numpy, scipy, sympy, mpmath,
numba, gmpy2 and python-flint. The folder `lean/` needs Lean 4.19.0 and no other library.
The times are those of one desktop computer with 8 threads. Run each command inside its
folder.

| Folder | Command | Time | The output contains |
|---|---|---|---|
| `certificate/` | `python -B run_all.py` | 6 min | `ALL CHECKS PASSED` |
| `certificate/` | `python -B further/run_further.py astra` | 2 min | `ALL 12 DATA FILES PROVED, totals as stored` |
| `certificate/` | `python -B further/run_further.py sol` | 30 min | `ALL 12 DATA FILES PROVED, totals as stored` |
| `certificate/` | `python -B ivtest.py fail slabs/s_3.0625_3.1250.npz` | 20 s | `CERTIFIED=False` in each of the 20 lines after the first |
| `lean/` | `lake build` | 4.5 min | `Build completed successfully.` |
| `lean/` | `lake build Audit` | 1 s | the axioms of 49 theorems |
| `lean/` | `lake build Refused` | 1 s | three errors (the build has to fail) |
| `lean/` | `lake build payne_dump` | 2 s | `Build completed successfully.` |
| `lean/` | `python -B tools/agree.py ../certificate` | 15 s | `RESULT: ALL AGREE` |
| `lean/` | `python -B tools/agree.py ../certificate control` | 10 s | `CONTROL: all four comparisons report DIFFER, as they must` |
| `lean/` | `.lake/build/bin/payne_dump check 0` | 10 s | `file 0: check = true` |

`run_all.py` first compares the SHA-256 of the data files and programs with the list in
`certificate/README.md`. It does not run the programs of `certificate/further/` or
`ivtest.py`, which have their own commands above. The command `lake build Refused` tries three false statements (a
sharper margin, a longer range of `d`, a sharper margin in the unbounded region), and Lean
refuses each. `tools/agree.py` compares what Lean and Python decode from the data files and
what they compute from them.

## Numerical comparison (not part of the proof)

`numerical/library_337.csv` lists the values plotted in Fig. 3 of the preprint (Section 6.4): for
337 planar domains, the largest ratio `lambda_1(Omega; V_AB) / Lambda_2(Omega)` found over the pairs
of centers, and `lambda_3 / Lambda_2`. The values were computed numerically and have no error
bounds. No step of the proof uses them. The programs that computed them are not in this
repository. See [`numerical/README.md`](numerical/README.md).

## What has to be trusted

- For the Python programs: Python, the listed packages and the programs themselves. Each
  theorem is tested by several programs. For Theorem 5, `verify_b.py` shares no code with
  the other two programs (`exactcheck.py` uses parts of `ivcheck.py`). The two programs in
  `certificate/further/` share no code with these three. The four programs for Theorem 7
  share no code.
- For the Lean check: the Lean kernel, and for the evaluation on the data also the Lean
  compiler (`native_decide`); the definitions that state the claim; and the conversion of
  the data files to the texts that Lean embeds, which `tools/agree.py` compares number by
  number.
- The written proof of the manuscript for everything else.

## Files

`SHA256SUMS.txt` lists the SHA-256 of the 145 files in the folders `certificate/` and `lean/`. The
preprint in `paper/` and the table in `numerical/` are not in this list, and
`numerical/README.md` gives the SHA-256 of the table. To compare:

```text
sha256sum -c SHA256SUMS.txt
```

## How this was made

The programs, the data files and the Lean files were written with AI models (Claude and GPT)
under the author's direction. The preprint describes their roles in its Declaration of
generative AI use.

## License

The files are released under the Apache License 2.0. See [`LICENSE`](../LICENSE). The preprint in
`paper/` is not covered by this license, and its copyright stays with the author.
