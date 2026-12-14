# Full spark diagnostic for Appendix C

This separate check tests the failure report in the four-point calculation. It repeats all 7,295 assigned spark searches with guards against reading an unassigned entry and overflowing a signed integer. The full four-point audit remains separate.

Use x86-64 Linux, Python 3.11 or later with the standard library, GNU C++ with C++17 support, and a writable temporary directory where shared libraries can be loaded. From the release root run

```sh
python3 -ISBu buildkits/spark_full.py buildkits/fourKit
```

The driver checks the source digests and the exact list of placements, builds a temporary library and calls each placement in order. It needs no saved results.

Require exit status zero, 7,295 lines of the form `CELL spark n h c p 1 nodes` and this final line

```text
PASS spark full 7295 read_before 0 overflow 0
```

An interrupted run gives no complete result. When comparing with the four-point audit, match each `(n,h,c,p)` and its node count across the original spark records.
