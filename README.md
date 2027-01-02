# Vibe Mathing

This page is about mathematics done in free time using AI agents and LLMs (a combination of Anthropic and OpenAI models via Research compute grants). Most of those findings were arrived at while working on other engineering problems (my main area) that also transfer to some math problems. I share some of these results in this repo. Please keep in mind that I am not actively pursuing these problems, but others might benefit from them (hopefully!). The results are checked by LEAN, programs or a proof assistant. Please feel free to reach out!

I do not keep track of the latest work on each posted problem. Please note that some results might be a little outdated.

> Status: the wording of this page is not final.

## Problems

| Problem | Result | How it is checked | Where |
|---|---|---|---|
| Kelvin's partition problem | `5.164472 < S* <= 5.288341397062`. The problem stays open. | Exact certificates and Python programs for three bounds. Lean 4 proves the four integer statements of the certificate behind the upper bound; the step from these statements to the theorem is a written proof. | [`kelvin/`](kelvin/README.md), [preprint](kelvin/paper/Kelvin_preprint_2027-01-01.pdf) |
| Payne's buckling comparison at index two | `lambda_3 <= Lambda_2` on every nonempty open planar set of finite area, with strict inequality on connected sets. Even indices from four on stay open. | Data files and Python programs (floating point with proved rounding bounds, rational numbers, ball arithmetic) for the two theorems that are proved with a computer. Lean 4 proves the finite statements behind one of them; the step from these statements to the theorem is a written proof. | [`payne/`](payne/README.md), [preprint](payne/paper/Payne_preprint_2027-01-01.pdf) |
| Erdős problem 1131 (interpolation nodes) | The least value of an interpolation integral for n = 2, 3, 4, 5 nodes, with two-sided bounds no wider than `4e-5`. The problem is not solved here. | Exact rational numbers: data files and Python programs. | [`three-constants/`](three-constants/README.md#erdős-problem-1131), [preprint](three-constants/paper/Three_constants_preprint_2026-08-14.pdf) |
| Erdős problem 1045 (product of distances) | For six points of diameter at most 2, the largest product of the squared distances is between `61159.2187` and `62999.9992`. The general problem is not solved here. | Exact numbers `a + b sqrt(3)`: the lower bound by hand, the upper bound by a Python search over ten cases. | [`three-constants/`](three-constants/README.md#erdős-problem-1045), [preprint](three-constants/paper/Three_constants_preprint_2026-08-14.pdf) |
| Schur-Siegel-Smyth trace problem | The constant is at least `1.7927`, a lower bound with an exact check. Larger numerical bounds were already published. | Rational numbers and intervals: one data file and Python programs. | [`three-constants/`](three-constants/README.md#schur-siegel-smyth-trace-problem), [preprint](three-constants/paper/Three_constants_preprint_2026-08-14.pdf) |

## Why

The aim is to learn which ways of working between a person and AI models lead to results
that others can check, and to carry those ways of working over to engineering problems.

## Layout

Each preprint or problem has its own folder with its own README, its own list of SHA-256
checksums and, where there is one, its own Lean package. The last three problems share one
preprint and one folder. The commands in a folder's README are run inside
that folder.

## License

The files are released under the Apache License 2.0, except where a folder's README says
otherwise. See [`LICENSE`](LICENSE).
