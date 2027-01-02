# Certified bounds for three extremal constants: programs and data files

Part of [Vibe Mathing](../README.md).

This folder holds the programs and data files behind certified bounds on three constants: one
for Erdős Problem 1131, one for Erdős Problem 1045 and the Schur-Siegel-Smyth trace constant.
One preprint covers the three problems.

> Preprint (14 August 2026): [`paper/Three_constants_preprint_2026-08-14.pdf`](paper/Three_constants_preprint_2026-08-14.pdf).
> It is the manuscript that this README refers to.

> The results and the comparison with the literature are those of August 2026. The files were
> added here in January 2027. I do not keep track of the latest work on these problems.
> Please note that some results might be a little outdated. See "Later work" below.

## Results and how each is checked

| Problem | Result | Check | Folder |
|---|---|---|---|
| [Erdős 1131](#erdős-problem-1131) | The least value `I*_n` of an interpolation integral, for n = 2, 3, 4, 5, with two-sided bounds no wider than `4e-5`. | Exact rational numbers. Data files with each step of the search, and a program that replays them. | `erdos-1131/` |
| [Erdős 1045](#erdős-problem-1045) | `61159.2187539903 <= Delta_max(6) <= 62999.9992` for six points of diameter at most 2. | Exact numbers `a + b sqrt(3)`. The lower bound can be checked by hand. The upper bound is a computer search over ten cases. | `erdos-1045/` |
| [Trace problem](#schur-siegel-smyth-trace-problem) | `lambda_SSS >= 1.7927`. Larger lower bounds were already published (1.80203, numerical). | Rational numbers and intervals with outward rounding. One data file. | `trace/` |

None of the three problems is solved here. This folder has no Lean check.

### Erdős problem 1131

For n nodes in `[-1, 1]` with Lagrange polynomials `l_k`, let `I` be the integral of
`l_1^2 + ... + l_n^2` over `[-1, 1]`, and let `I*_n` be its least value. The problem asks
whether `I*_n = 2 - (1 + o(1))/n`.

| n | `I*_n` is in | `n (2 - I*_n)` is in |
|---|---|---|
| 2 | `[1.333293333333, 1.333333333334]` (exact value 4/3) | `[1.333333333333, 1.333413333334]` |
| 3 | `[1.599973333333, 1.600000000000]` | `[1.200000000000, 1.200080000000]` |
| 4 | `[1.710738107401, 1.710758107402]` | `[1.156967570395, 1.157047570396]` |
| 5 | `[1.772593339953, 1.772609339954]` | `[1.136953300231, 1.137033300232]` |

For n = 4 to 10 the programs also prove that two classical families of nodes (Fekete and
extended Chebyshev) do not give the least value.

### Erdős problem 1045

For n points in the plane with diameter at most 2, let `Delta` be the product of the squared
distances over all pairs, and let `Delta_max(n)` be its largest value. For n = 6:

```text
2^33 (2 - sqrt(3))^9  <=  Delta_max(6)  <=  62999.9992
```

The left side is 61159.2187539903..., and the two sides differ by a factor of 1.0301. The
upper bound uses the list of ten possible cases that follows from a theorem of Cambie, Decadt,
Dong, Hu and Tang (arXiv:2603.07088).

### Schur-Siegel-Smyth trace problem

`lambda_SSS` is the smallest limit point of the average of the conjugates of totally positive
algebraic integers. The data file holds 97 polynomials published by Flammang
(arXiv:1907.09407) with rational multipliers. The program proves the inequality behind
`lambda_SSS >= 1.7927` for all `x > 0`. The value is below the published record. The
contribution is the exact check.

## How to check

The programs need Python 3. Two of them need one package each: numpy for `_certify_controls.py`
and sympy for `_descartes_census.py`. The times are those of one desktop computer. Run each
command inside its folder.

| Folder | Command | Time | The output contains |
|---|---|---|---|
| `erdos-1131/` | `python -B _certify_ub.py` | 1 s | `ALL UB WITNESSES CERTIFIED` |
| `erdos-1131/` | `python -B _certify_lb.py 4` (also 2 and 3) | 20 s | `CERTIFIED n=4` |
| `erdos-1131/` | `python -B _certify_lb.py 5` | 4 h * | `CERTIFIED n=5` |
| `erdos-1131/` | `python -B _certify_table.py 2 3 4 5` | 1 s | `VERDICT: CERTIFIED` |
| `erdos-1131/` | `python -B _certify_gaps.py` | 1 s | `ALL GAP THEOREMS CERTIFIED` |
| `erdos-1131/` | `python -B _recheck_collapse_halfspace.py --quick` | 30 s | `RESULT: CLEAN` |
| `erdos-1131/` | `python -B _certify_controls.py` | 1 min | `ALL 27 CONTROLS PASS` |
| `erdos-1045/` | `python -B _enum_cases_n6.py` | 5 s | `PASS` for both gates |
| `erdos-1045/` | `python -B _sweep_n6.py --controls-only` | 10 s | `SWEEP CONTROLS: ALL OK` |
| `erdos-1045/` | `python -B _mutation_test_s7.py` | 35 s | `RESULT: PASS` |
| `erdos-1045/` | `python -B _sweep_n6.py --budget=16000000 --tmax=14400` | 85 min * | `ALL 10 CASES CERTIFIED` |
| `trace/` | `python -B _certify_floor.py` | 2.5 min | `ALL GATES PASS` |
| `trace/` | `python -B _battery_fail_closed.py --skip-slow` | 35 s | `BATTERY PASS` |
| `trace/` | `python -B _descartes_census.py` | 10 s | `ALL FIGURES MATCH` |

The commands without a star were run again in January 2027 on the files in this folder. The
two commands with a star were last run in August 2026. Their outputs are stored in
`erdos-1131/cert_n5.log` and `erdos-1045/_sweep_results_n6.txt`. The lower bound for n = 5 in
problem 1131 and the upper bound in problem 1045 rest on these two runs.

`_enum_cases_n6.py` writes `_cases_n6.txt`, and the full sweep writes `_sweep_results_n6.txt`.
Run them in a copy of the folder if you want to compare with the stored files. The sweep uses
six processes.

## Later work

These reports appeared after August 2026. They are listed as reported and have not been checked here.

- Problem 1045: [Yu](https://github.com/spiderduckpig/erdos-1045) reports that the maximum for
  six points equals the lower bound above, with a Lean proof.
- Problem 1131: [arXiv:2612.04889](https://arxiv.org/abs/2612.04889) reports the limit of
  `n (2 - I*_n)` as 1.0942..., and [another repository](https://github.com/Ghuffy1/erdos-1131-exact-minimum)
  reports an exact rule for every n.
- Trace problem: [Tomar](https://hexagonmath.org/2611.00471v2) reports
  `1.8022225 < lambda_SSS < 1.8070809` with a Lean check.

## What has to be trusted

- Python and the programs themselves. For problem 1131, the program that checks the data files
  is separate from the one that searches, and both use the exact arithmetic in `_lib_exact.py`.
- For problem 1045, the theorem that leaves ten cases, and the search program. The search
  stores its results and not each step, so a full check means a new run.
- The written proofs of the preprint for everything else.

## Files

The names and contents of the programs and data files are those of August 2026. Some comments in
the programs refer to internal notes that are not part of this repository. `SHA256SUMS.txt`
lists the SHA-256 of the files in the three problem folders. To compare:

```text
sha256sum -c SHA256SUMS.txt
```

## How this was made

The programs were written and audited with AI models (Claude and GPT) under the author's
direction. Only the trace problem ended with a clean audit verdict. The last audit rounds on
problems 1131 and 1045 ended with open findings about the checking tools, and none of these
findings changes a bound given here. The preprint describes them in its section on limitations
and describes the roles of the models in its Declaration of generative AI use.

## License

The files are released under the Apache License 2.0. See [`LICENSE`](../LICENSE). The preprint in
`paper/` is not covered by this license, and its copyright stays with the author.
