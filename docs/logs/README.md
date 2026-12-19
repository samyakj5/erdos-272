# Recorded computation output

All numerical groups in this internal Linux replay passed. These files contain the **top-level command output** for the first 18 groups, including the distribution checks and two supporting Lean checks. We include 23 additional logs and tables used in the checks. The full temporary working directories are omitted. The [nineteenth group](../endpoint-internal.json) checked the endpoint theorems. See the [verification record](../status.md) for the timeout and successful resumption and the [public runs](../numerical-ci.md) for the separate GitHub calculations.

The run used the v3.7.1 inputs. All 20,477 entries under `buildkits/` and the six archive digests and sizes match [v3.7.2](https://github.com/samyakj5/erdos-272/releases/tag/v3.7.2). The additional printed-table program ran on v3.7.2. The [machine-readable record](../replay-numerical.json) gives the original transcript digests, selected lines, times and exit codes. [FILES.json](../../FILES.json) gives the digests of these public copies. Where marked, temporary paths are abbreviated and trailing whitespace removed. No calculation lines were omitted.

| Output | Began, UTC | Ended, UTC | Exit | Copy |
| --- | --- | --- | ---: | --- |
| [Distribution](01.txt) | 2026-12-14 13:56:21 | 2026-12-14 14:33:29 | 0 | original |
| [21 through 24](02.txt) | 2026-12-14 14:33:15 | 2026-12-14 15:50:06 | 0 | normalized |
| [Pairs and prices](03.txt) | 2026-12-14 13:57:27 | 2026-12-14 14:22:25 | 0 | original |
| [Additional printed tables](04.txt) | 2026-12-14 14:28:46 | 2026-12-14 14:29:25 | 0 | original |
| [Middle geometry](05.txt) | 2026-12-14 14:24:30 | 2026-12-15 00:24:44 | 0 | original |
| [Common five-set](06.txt) | 2026-12-14 13:57:27 | 2026-12-14 13:59:52 | 0 | original |
| [Long avoiders on 70–149](07.txt) | 2026-12-14 13:57:27 | 2026-12-14 14:21:30 | 0 | normalized |
| [Direct comparisons on 150–299](08.txt) | 2026-12-14 13:57:27 | 2026-12-14 14:05:35 | 0 | normalized |
| [Geometric comparisons on 150–299](09.txt) | 2026-12-14 13:58:05 | 2026-12-14 18:02:13 | 0 | original |
| [Four-point comparisons](10.txt) | 2026-12-14 13:57:06 | 2026-12-14 20:38:50 | 0 | normalized |
| [Guarded diagnostic](11.txt) | 2026-12-14 13:57:27 | 2026-12-14 16:51:29 | 0 | original |
| [Weighted triples, size five and common-pair endpoints at size six](12.txt) | 2026-12-14 13:58:05 | 2026-12-15 01:56:39 | 0 | original |
| [Lower pivots for size six](13.txt) | 2026-12-14 13:57:26 | 2026-12-14 19:42:26 | 0 | original |
| [Upper pivots for size six](14.txt) | 2026-12-14 13:57:26 | 2026-12-15 01:00:44 | 0 | original |
| [Appendix A](15.txt) | 2026-12-14 13:57:26 | 2026-12-14 14:19:29 | 0 | normalized |
| [Appendix B](16.txt) | 2026-12-14 13:57:26 | 2026-12-14 21:54:17 | 0 | original |
| [Optional middle lemmas](17.txt) | 2026-12-14 15:16:58 | 2026-12-14 15:20:15 | 0 | original |
| [Additional middle lemmas](18.txt) | 2026-12-14 15:13:25 | 2026-12-14 15:16:29 | 0 | original |

## Supporting files

* Middle geometry ([prices](05-prices.txt), [core](05-core.txt), [nine](05-nine.txt))
* Geometric comparisons on 150–299 ([band0](09-band0.txt), [band1](09-band1.txt), [band2](09-band2.txt), [band3](09-band3.txt), [band4](09-band4.txt), [band5](09-band5.txt), [band6](09-band6.txt), [band7](09-band7.txt))
* Four-point comparisons ([audit](10-audit.txt), [progress](10-progress.txt), [index](10-index.txt), [03229](10-03229.txt), [04180](10-04180.txt))
* Weighted triples, size five and common-pair endpoints at size six ([endpoint](12-endpoint.txt), [ledger](12-ledger.txt))
* Appendix B ([run](16-run.txt), [audit](16-audit.txt), [independent](16-independent.txt))
* Optional middle lemmas ([kernel](17-kernel.txt))
* Additional middle lemmas ([kernel](18-kernel.txt))

The size-four progress log records one resumption. For 03229 the initial comparison left 15 leaves, which the follow-up in the same log handles. The separate guarded run for 04180 is included in the final audit of 9,814 jobs. The 03229 log abbreviates a temporary path. Compare the index, audit and progress log digests with the machine-readable record. The three geometry logs supply the extra output lines for the 42, 499 and 296 tests.

## Reproduce or inspect

[REPLAY.md](../../REPLAY.md) gives the required software, inputs, commands and expected results. To reproduce the computations, use a clean checkout and the six archives. Compare the mathematical quantities and the checks that determine coverage. Timing, working directories and the order of parallel output can vary.

To check only these logs against the repository inventory and the selected result lines, run `python3 -ISB examples/check_run_logs.py` at the repository root. This also compares the computational input inventory with the recorded one. It does not run the underlying calculations.

For the argument assigning a hypothetical counterexample to a case, see [coverage](../coverage.md). The calculations rely on the written reductions. A successful replay does not by itself establish those reductions or an all-range Lean proof.
