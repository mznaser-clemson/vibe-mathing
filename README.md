# Vibe Mathing

Mathematics done in free time with AI models. The results are checked by programs or by a
proof assistant, and each entry below states what was checked and how.

> Status: private draft. The wording of this page is not final.

## Problems

| Problem | Result | How it is checked | Where |
|---|---|---|---|
| Kelvin's partition problem | `5.164472 < S* <= 5.288341397062`. The problem stays open. | Exact certificates and Python programs for three bounds. Lean 4 proves the four integer statements of the certificate behind the upper bound; the step from these statements to the theorem is a written proof. | [`kelvin/`](kelvin/README.md) |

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
