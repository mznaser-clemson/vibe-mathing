# Numerical comparison of Section 6.4

Part of the [Payne folder](../README.md) of Vibe Mathing. This folder is not part of the proof.
It holds the values that are plotted in Fig. 3 of the
[preprint](../paper/Payne_preprint_2027-01-01.pdf) and described in its Section 6.4.

## The table

`library_337.csv` has one row for each of 337 bounded planar domains.

| Column | Meaning |
|---|---|
| `domain` | label of the domain in the computation |
| `largest_ratio` | largest value of `lambda_1(Omega; V_AB) / Lambda_2(Omega)` found over the pairs of centers `{A, B}` |
| `lambda3_over_Lambda2` | `lambda_3(Omega) / Lambda_2(Omega)` |
| `lambda3_corrected` | 1 in the 4 rows where `lambda_3 / Lambda_2` was corrected after the first computation |
| `points_removed` | 1 in the 20 rows where the library defined the domain with finitely many points removed |

The rows are in decreasing order of `largest_ratio`. The largest value is 0.9620, for a domain
with two lobes, and `lambda_3 / Lambda_2` is 0.9546 for this domain.

## How the values were computed

The values were computed in floating point, with finite elements for 177 of the domains and with
a spectral method on a conformal image for the other 160. For each domain the pair of centers was
varied by a local search from several starting pairs. The values have no error bounds: the
eigenvalues are approximations, and the search may miss the largest ratio. No step of the proof
uses them.

The programs that computed the values and the definitions of the shapes are not in this
repository.

## Notes on the rows

- The results file of the computation had 344 entries. Seven of them repeated a set that was
  already in the library, and the table keeps one row for each set. `notch B` repeated
  `PEANUT`, and `multistart gap 5021` repeated `max-t shape 1`. `1.25x1 pinned off centre`
  and `maxmu pins_Exy 7106` were the rectangle of `grid rectangle 1.25x1`,
  `maxmu pins_Exy 7103` and `maxmu pins_gE 7203` were the rectangle of
  `grid rectangle 1.5x1`, and `maxmu pins_Exy 7105` was the rectangle of
  `maxmu pins_Exy 7102`.
- Four shapes have two rows each, because they were computed once with the spectral method and
  once with finite elements on an approximation by small squares, which is a different set: the
  disk (`disk`, `grid disk`) and three annuli (`annulus 0.1`, `0.3`, `0.5` and `grid annulus 0.1`,
  `0.3`, `0.5`). The largest ratios of the two rows differ by 1 to 4 percent.
- Where `points_removed` is 1, the computation left out the removed points, and the row holds
  the values of the domain without them. Removing finitely many points does not change the two
  membrane eigenvalues and does not lower `Lambda_2`, so both ratios of the domain with the
  points removed are at most the ratios in the row.
- Where `lambda3_corrected` is 1 (`grid plus`, `grid annulus 0.3` and
  `grid square, central square hole` 0.25 and 0.75), the first computation stored a wrong
  `lambda_3`: the eigenvalue solver had returned one copy of a double eigenvalue. The table
  holds the values of a second computation that asked for more eigenvalues. This second
  computation covered all domains computed with finite elements. It changed `lambda_3` in
  these four rows, and it did not lower `Lambda_2` in any row, so `largest_ratio` was not
  changed.

SHA-256 of `library_337.csv`:

```text
596d071836d5cdabaad9a894a2e866b20cdc5c99f14b2968923bc33db6bbc18e
```
