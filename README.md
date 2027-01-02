# Vibe Mathing

This page is about mathematics done in free time using AI agents and LLMs (a combination of Anthropic and OpenAI models via Research compute grants). Most of those findings were arrived at while working on other engineering problems (my main area) that also transfer to some math problems. I share some of these results in this repo. Please keep in mind that I am not actively pursuing these problems, but others might benefit from them (hopefully!). The results are checked by LEAN, programs or a proof assistant. Please feel free to reach out!

> Status: the wording of this page is not final.

## Problems

| Problem | Result | How it is checked | Where |
|---|---|---|---|
| Kelvin's partition problem | `5.164472 < S* <= 5.288341397062`. The problem stays open. | Exact certificates and Python programs for three bounds. Lean 4 proves the four integer statements of the certificate behind the upper bound; the step from these statements to the theorem is a written proof. | [`kelvin/`](kelvin/README.md) |
| Payne's buckling comparison at index two | `lambda_3 <= Lambda_2` on every nonempty open planar set of finite area, with strict inequality on connected sets. Even indices from four on stay open. | Data files and Python programs (floating point with proved rounding bounds, rational numbers, ball arithmetic) for the two theorems that are proved with a computer. Lean 4 proves the finite statements behind one of them; the step from these statements to the theorem is a written proof. | [`payne/`](payne/README.md), [preprint](payne/paper/Payne_preprint_2027-01-01.pdf) |

## Why

The aim is to learn which ways of working between a person and AI models lead to results
that others can check, and to carry those ways of working over to engineering problems.

## Layout

Each problem has its own folder with its own README, its own list of SHA-256 checksums and,
where there is one, its own Lean package. The commands in a folder's README are run inside
that folder.

## License

The files are released under the Apache License 2.0, except where a folder's README says
otherwise. See [`LICENSE`](LICENSE).
