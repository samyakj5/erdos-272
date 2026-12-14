# Pair cases and supplementary prices

Use 64-bit Linux, CPython 3.11 or later and Go 1.22 or later. Install both toolchains locally. Only their standard libraries are needed. The Go cache must be writable and the temporary directory must permit execution.

From the release root, choose a new output directory and run

```sh
python3 -ISBu buildkits/run_pairs.py pairs-output -j 4
```

The driver verifies source digests and runs offline. The worker count affects only the 480 small-board cases. The dedicated 69-point check uses the same two enumeration sources as the 53- and 59-point checks. The driver stages them automatically.

Require exit status zero and the final line

```text
PASS cove, anchored prices 53/59/69 and seven supplements
```

The output directory contains fresh transcripts and the `cove/` and `additional/` results. The checks cover the eight avoidance-size calculations, 7,413, 11,223 and 20,465 anchored placements through 53, 59 and 69 respectively, and seven supplements including 936 strict price comparisons with minimum margin four. After an interrupted run, choose a new output directory. The remaining proof packages have separate replay instructions.
