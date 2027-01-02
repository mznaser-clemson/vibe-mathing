# Two further programs for the matrix condition of Theorem 5

Part of [`certificate/`](../README.md).

During a review of the proof, two models of OpenAI each wrote their own programs for the
conditions of Theorem 5. They received the written proof and the 13 data files. The programs
of the folder `certificate/` were not given to them. Each model's program proves the matrix
condition (21) of the paper for all 12 data files, with its own rules for halving the boxes.

| Folder | Written with | Program for the matrix condition | Boxes | Control matrices |
|---|---|---|---|---|
| `gpt-6.2-sol/` | GPT-6.2 Sol | `work/rigorous.py`, which uses `work/slabs.py` and `work/end.py` | 3,658 | 803,696 |
| `gpt-6.3-astra/` | GPT-6.3 Astra | `work/slabs.py`, which uses `work/solver.py` | 2,906 | 637,032 |

## What is in the folders

- `work/` holds the files as the models left them, byte for byte. Besides the programs of
  the table, it holds the other programs that each model wrote in the same review (tests of
  identities and of the conditions of Theorem 7, control values and a numerical
  comparison). The driver below does not run these.
- `gpt-6.2-sol/one.py` was added afterwards and was not written by the model. The model ran
  its program on the first data file. `one.py` calls the same functions of `work/rigorous.py`
  for one data file, chosen by its number 0 to 11.
- `logs/` holds the outputs of earlier runs, one file per data file. In `gpt-6.2-sol/logs/`,
  the files `slab_1.log` to `slab_11.log` are from the runs during the review, and
  `slab_0.log` is from a run on 1 January 2027 in the layout that the driver builds. The
  logs in `gpt-6.3-astra/logs/` are from a repeat of the model's run during the review.
- `run_further.py` is the driver. It was written for this folder and is not part of either
  model's work.

## How to run

The programs need Python 3 with numpy, scipy, mpmath, numba and python-flint. Run the
commands in the folder `certificate/`.

```text
python -B further/run_further.py astra
python -B further/run_further.py sol
```

The first command takes about 2 minutes and the second about 30 minutes on one desktop
computer. Both programs expect a folder with `work/`, the data files under
`certificate-069/slabs/` and a text `proof.md` that lists the SHA-256 of the data files.
The driver builds this folder in the temporary directory of the system, runs the program
there for each data file, prints the number of boxes and of control matrices, and removes
the folder. It writes nothing into this repository.

When all 12 data files were run and the totals equal the numbers of the table above, the
last line is `ALL 12 DATA FILES PROVED, totals as stored`. A run on chosen data files ends
with the line that begins with `total:`. A failed run ends with a line that begins with
`FAILED:`. Single data files are chosen by their numbers, and the time limit per data file
(1,800 seconds by default) can be changed:

```text
python -B further/run_further.py sol 0 1 timeout=600
```

## What these programs add

They repeat the proof of the matrix condition of Theorem 5 with code that shares nothing
with `ivcheck.py`, `exactcheck.py` and `verify_b.py`. They are not needed for the proof, and
`run_all.py` does not run them.
