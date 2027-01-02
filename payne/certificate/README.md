# Data files and Python programs for Theorems 5 and 7

Part of [`payne/`](../README.md).

Theorems 5 and 7 of the paper are proved with a computer. Each of them reduces to matrix
conditions on coefficient fields, and the fields are stored in data files. This folder holds
the data files and the programs that prove the conditions. The manuscript explains why the
programs prove the conditions. Comments in the programs name working notes (for example
`ENDPIECE.md` and `NOTES.md`) that are not in this repository. The conditions that the
programs test and the format of the data files are stated in the manuscript (Sections 4.3
and 5.2 and the Appendix).

## Files

| File | Content |
|---|---|
| `slabs/s_*.npz` | Twelve files of coefficients for Theorem 5. The name of a file holds its interval of `d sqrt(Lambda_2)`. |
| `END_eps0.8.npz` | The fields of Theorem 7. |
| `ivcheck.py` | Theorem 5, floating point with proved rounding bounds. |
| `exactcheck.py` | Theorem 5, rational numbers. |
| `verify_b.py` | Theorem 5, rational numbers. Written separately from a description of the method, and shares no code with `ivcheck.py`. |
| `chaincheck.py` | Theorem 5, the twelve intervals cover `[0, 25/8]`. It reads the logs that `ivcheck.py` and `exactcheck.py` write with the option `log=`. |
| `endcheck.py`, `endcheck2.py`, `endcheck_fresh/endcheck.py` | Theorem 7, ball arithmetic. Three programs. |
| `endcheck_blind.py` | Theorem 7, rational numbers and intervals. |
| `endcheck_fresh/symbolic.py` | Exact identities for the fields of Theorem 7. |
| `endtest.py` | With the word `poles`: the coefficients omitted at `r = 0` and `r = k` vanish. |
| `endcheck_fresh/formulas.py`, `endcheck_fresh/tm.py` | Modules of the programs in `endcheck_fresh/`. |
| `lead_end.py` | Tests the conditions of Theorem 7 at sample points. It is not part of the proof. |
| `ivtest.py` | Tests of `ivcheck.py`. With the word `fail` and a data file, `ivcheck.py` is applied to 20 changed versions of that file (see below). It is not part of the proof. |
| `further/` | Two further programs for the matrix condition of Theorem 5, written with GPT-6.2 Sol and GPT-6.3 Astra, and a driver. See [`further/README.md`](further/README.md). |
| `run_all.py` | Compares the fingerprints below and runs the programs. |

## How to run

The programs need Python with the packages numpy, scipy, sympy, mpmath, numba, gmpy2 and
python-flint. Do not use the option `-O` of Python, as it switches off the tests inside the
programs.

```text
python -B run_all.py
```

This command compares the fingerprints below, runs the programs, stops at the first failure
and ends with the line `ALL CHECKS PASSED`. It takes about 6 minutes on one desktop
computer and uses up to 8 processes. The log of one run is `verification/run_all.txt`.

Use this command in place of single programs, for three reasons. The programs use `assert`.
`endcheck_blind.py` does not compare the shapes of the arrays with the break points, so it
may judge only a file with the fingerprint listed here. `verify_b.py slab K` proves the
interval that is written in file `K`, and only `verify_b.py chain` joins the intervals.

## Test with changed data files

```text
python -B ivtest.py fail slabs/s_3.0625_3.1250.npz
```

The first line of the output is the unchanged file. Each of the 20 lines after it is a
changed version: one coefficient changed, the sign of a field reversed, a wider interval
of `d`, a broken parity or edge value, changed constants, another function `h`, a changed
function `Upsilon`, a negative value at the mediator. For the file above and for
`slabs/s_2.9375_3.0000.npz`, all 20 lines contain `CERTIFIED=False`. For
`slabs/s_0.0000_0.5000.npz`, four lines contain `CERTIFIED=True`: with three of the
changed coefficients the fields still satisfy the conditions, and the wider interval is
not a change for this file, whose interval starts at 0. No results are recorded
here for the other nine files. The run takes about 20 seconds.

The fingerprints of the files in `further/` are in [`../SHA256SUMS.txt`](../SHA256SUMS.txt).
They are not in the list below, which is the list that `run_all.py` compares.

## Hashes (sha256)

* `chaincheck.py` `9aa74f619c353f5103aabf375604e0f2f174ce34f37ac6d59730599cf0fa1e78`
* `endcheck.py` `25f5934e94dd1b1eaa55a9c86904eb8f94a8449c64c83b302f6b5b56ca763c90`
* `endcheck2.py` `e462d724c73b8facd172a2b2c97716166b920df0975c6229bd2a076b122d0302`
* `endcheck_blind.py` `3c6ea62a3bb3bef7ac7ea3a7b6a303e6a1f382d93290ddd537fc96525ad834af`
* `exactcheck.py` `7688f76b7e665e61c31a71942c9c3fe718fd36996ab2cfd101b7686feaf37529`
* `ivcheck.py` `a030fd72e32738f2ac21b8895965318dae1fa5a3d30efa6dd5d5c790c93c9add`
* `lead_end.py` `f1afb1caf3c3d401c193dd5ac9af70288c9331cd709314d8e7f0c9697f997df1`
* `endtest.py` `87ce03d8688ceb0b08001e8fa06aa10a4dfe15fa65f67e428fc22db5068a76d2`
* `verify_b.py` `716b85ce8a55ce78d424df93cdd0b652cf6c4cc10450396b55ae26c32bb8f1c1`
* `ivtest.py` `a5494e7a88d4d08cb0275289b1e4c17330e22e7d38796d3332b0dd27bab711b2`
* `endcheck_fresh/endcheck.py` `165c35fbcc8c8e15c4587db662ed425d8f93bdd6f44f444bee397dd6aa0dcbaf`
* `endcheck_fresh/tm.py` `da390f63234c3ac8e710667c9ca6ee83447424e99aea717f2d5d34a25e97fe28`
* `endcheck_fresh/formulas.py` `7c772fdf72ded81596583155403e60a5ed8af94e167a4567cfd3edb049da26a9`
* `endcheck_fresh/symbolic.py` `b0f8f75fd531e43c7d9442c896387213c1f75b806b74a5206ec9e91374fc55fc`
* `END_eps0.8.npz` `a36f38aefd47ac0833a23b95d59f72516c2b8b7b84e98accb6760d0a07246daf`
* `slabs/s_0.0000_0.5000.npz` `170ec1c4d19c85c51bff462d8e5e780994371a89c2d85097716d0e017378dcb2`
* `slabs/s_0.5000_1.0000.npz` `d6e09a3b57c471d26df9f7cb296c20f11ae926c69ce954df14237bbd84e05147`
* `slabs/s_1.0000_1.5000.npz` `2aa11802f27a1409ccfc12fd53946ac387c2bf181fa55f105183a17288aad88f`
* `slabs/s_1.5000_1.8750.npz` `d310e72a7fa98ee2edd4798949a99c2315b296f013c1d41d81047c817881ea9a`
* `slabs/s_1.8750_2.1250.npz` `944820ac4d541e44bcc8d8050f01a39f936bea68ae2d9cbdbe20e6042ac5b096`
* `slabs/s_2.1250_2.3750.npz` `8149a9f75219d04d024dc743aefda374599be9190227b24fd4a16772f757e23c`
* `slabs/s_2.3750_2.6250.npz` `0f75d34663052416139cdbebe6c9e4a6e475d4ec9b7e5e2d6c7ebabdd017d447`
* `slabs/s_2.6250_2.8125.npz` `32540b42f884e20d5455d1b1f0c3acaa7e0bed5a355a23a63afdfe2e4f12333b`
* `slabs/s_2.8125_2.9375.npz` `acba9489c30d8a7e93c4e924538e8d1aac3d493f77edd59ec2cb10f0bcb2b60c`
* `slabs/s_2.9375_3.0000.npz` `5dc8dde6a180ec22e8a4c445c51c29159265f27e99e9441ca9a5a0fa856bf15e`
* `slabs/s_3.0000_3.0625.npz` `588018920510e40898017edc7769021cc4e4a51dea3008c6428935667c04ac5a`
* `slabs/s_3.0625_3.1250.npz` `a03e225d5785854d85886e2c0095cd5560f2ffe416cd3e1260f77ee6bccf2586`
