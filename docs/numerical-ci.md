# Public numerical checks for Erdős #272

On 19 December 2026 we launched the five manual GitHub Actions runs below. They cover the long numerical groups in the [v3.7.2 replay](../REPLAY.md), plus the certificate at 21 and two supporting calculations. **All five final audits passed.** The group numbers refer to the [original internal logs](logs/README.md).

| Groups | Calculation and method | GitHub run | Required final check |
| --- | --- | --- | --- |
| 10, 11 | [Four-point comparisons and guarded diagnostic](four-ci.md) | [50498846263](https://github.com/samyakj5/erdos-272/actions/runs/50498846263) | 9,814 jobs including the guarded case, 7,295 diagnostic counts |
| 02, 03, 05, 06, 09 | [Certificate at 21, prices and geometry](geometry-ci.md) | [50499092597](https://github.com/samyakj5/erdos-272/actions/runs/50499092597) | Certificate, small common pairs, both geometry schedules and the five-set supplement |
| 13, 14 | [Size-six pivots](pivots-ci.md) | [50499397732](https://github.com/samyakj5/erdos-272/actions/runs/50499397732) | Lower comparisons, upper lists and their union of 710 |
| 16 | [Appendix B](appendix-ci.md) | [50499576950](https://github.com/samyakj5/erdos-272/actions/runs/50499576950) | Both verifiers on 684 outputs covering 660 comparisons |
| 12 | [Size five and the common-pair endpoints](five-ci.md) | [50499770616](https://github.com/samyakj5/erdos-272/actions/runs/50499770616) | 2,041 entries, weighted triples and endpoint tables |

## Saved audit results

All 116 jobs passed. The 111 input jobs include two builds that supply compiled libraries. The other 109 input jobs and all five final jobs have saved text archives below.

The final jobs check that every required task ran and that the results agree with the release tests. Each row below links to the final job, the job records with SHA-256 digests and a copy of the numerical output. These copies are part of the repository, so they remain available after the temporary GitHub artifacts expire.

| Calculation | Final job | Finished in UTC | Record | Output |
| --- | --- | --- | ---: | ---: |
| Size five | [Passed](https://github.com/samyakj5/erdos-272/actions/runs/50499770616/job/155894208373) | 2026-12-19 19:17:27 | [14 inputs](ci-numerical/five.json) | [15 archives](ci-numerical/five.zip) |
| Pivots | [Passed](https://github.com/samyakj5/erdos-272/actions/runs/50499397732/job/155912855404) | 2026-12-19 19:42:33 | [14 inputs](ci-numerical/pivots.json) | [15 archives](ci-numerical/pivots.zip) |
| Certificate and geometry | [Passed](https://github.com/samyakj5/erdos-272/actions/runs/50499092597/job/155932679362) | 2026-12-19 20:28:14 | [19 inputs](ci-numerical/geometry.json) | [19 archives](ci-numerical/geometry.zip) |
| Appendix B | [Passed](https://github.com/samyakj5/erdos-272/actions/runs/50499576950/job/155934519101) | 2026-12-19 20:34:36 | [13 inputs](ci-numerical/appendix.json) | [14 archives](ci-numerical/appendix.zip) |
| Four-point comparisons | [Passed](https://github.com/samyakj5/erdos-272/actions/runs/50498846263/job/155969626453) | 2026-12-19 22:34:09 | [51 inputs](ci-numerical/four.json) | [51 archives](ci-numerical/four.zip) |

From a checkout containing this page, use Python 3.11 or later. The first command verifies all the saved records. The other two list the files from the size-five audit and print its ledger.

```bash
python3 -ISB examples/check_numerical_ci.py
python3 -ISB examples/check_numerical_ci.py five --show five-report
python3 -ISB examples/check_numerical_ci.py five --show five-report/ledger-audit.txt
```

The [reader](../examples/check_numerical_ci.py) checks 111 input records, 5 audits and 114 archives. Each ZIP contains the original GitHub job archives, including the final audit. We keep only the digests for jobs transferring compiled libraries. The reader verifies the job list, file sizes, hashes, run IDs and the links between the outputs and the final audit. It does not execute the archived files. For a fresh calculation use the [replay instructions](../REPLAY.md).

Use any saved group name in place of `five` and a job label from the corresponding JSON record. To check separately downloaded GitHub archives, put the unmodified `audit-<group>.zip` and any additional job ZIPs in a directory and pass `--archives DIRECTORY` with the group name.

The [split Lean replay](inputs-ci.md#public-result) passed for the preliminary bounds and case selection on 22–299. The [review questions](inputs-ci.md#from-the-bounds-to-the-calculations) explain which mathematical arguments connect the cases to the computations.

### Quick comparison with the release

Run `python3 -ISB examples/compare_numerical_ci.py` from the same checkout. It compares the saved evidence with the [original logs](logs/README.md) in memory, without installing a compiler. The [comparison code](../examples/compare_numerical_ci.py) checks the following.

* **Size five.** Match the 1,106 primary keys and 935 further entries to the two lists in the original ledger. Check the margins, exceptional entry and summary.
* **Pivots.** Match the 489 lower, 705 ordinary and nine supplementary calls to the joined files. Check the two reported pivot totals against the original logs.
* **Geometry.** Compare the pass lines for groups 02, 03 and 06, the 42 selected tests except for their elapsed times, all 795 middle calls and all 256 upper ranks, methods and box counts. The single-slot plan is distributed over 32 slots in the same order.
* **Appendix B.** Reconstruct the 660 indices and 684 logs, check the three subdivisions of board 61 for gaps or overlap, and compare the outcome counts and direct margin against the released records.
* **Four points.** Compare the 9,813 ordinary commands and the identifiers and methods of all 9,814 index entries. Match the new log hashes to the new index, including the guarded case, and compare the common calculation and every SPARK placement against the original outputs.

For $k\ge7$, use the [case reader](geometry-cases.md) to match all 11,442 required geometry codes and the 41 extra common-five results to the logs. It also locates an individual case by board, sizes and alternative.

For a more detailed four-point check, run `python3 -ISB examples/read_four_ci.py`. This applies the [release readers](four-ci.md#reading-the-saved-outputs) to all 9,814 four-point logs, including the 11 arms of the guarded case.

The comparison checks the recorded data. It cannot recover an unprinted branch of a search or establish the mathematical rules used to discard it.

## How to check a run

1. Open the run and check its commit against the workflow links below. Each workflow starts from a clean checkout. The [shared checks](../examples/replay_ci/records.py) pin the release inputs under `buildkits/`. The 21-point certificate also requires two archives with pinned hashes.
2. Open the final job, labelled **Check** or **Read all**. It must have run to completion. A green build or individual shard only certifies that step. The final job checks that the outputs belong to this run and cover the prescribed worklist, then applies the full checks described in the method link.
3. Compare the final output with the relevant [release logs](logs/README.md). The saved records preserve the final checks and numerical outputs. The [verification guide](../REPLAY.md) gives the single-machine commands.

### Exact workflow revisions

* [Four-point comparisons and guarded diagnostic at `47446fc10437`](https://github.com/samyakj5/erdos-272/blob/47446fc104372fdaa0fec9201be85a2e4fbc02d2/.github/workflows/four-replay.yml)
* [Certificate at 21, prices and geometry at `ae88471100be`](https://github.com/samyakj5/erdos-272/blob/ae88471100bec4c7f5d07c5633604ed1ebd21635/.github/workflows/geometry-replay.yml)
* [Size-six pivots at `380bfb0a40bd`](https://github.com/samyakj5/erdos-272/blob/380bfb0a40bd07cf3240711797f257ba455a3d56/.github/workflows/pivots-replay.yml)
* [Appendix B at `97da17856bad`](https://github.com/samyakj5/erdos-272/blob/97da17856bad02ea2e354fac8cf2fb5837e28399/.github/workflows/long-replay.yml)
* [Size five and the common-pair endpoints at `5733d4fe27ac`](https://github.com/samyakj5/erdos-272/blob/5733d4fe27ac2daf68e3390991ed7d7d5e876f46/.github/workflows/five-replay.yml)

## What the checks establish

A successful run reproduces finite calculations on the listed inputs. Their use in the proof depends on the [case assignment](coverage.md) and the lemmas justifying its hypotheses. The schedules cover selected groups of the [internal replay](status.md). The shorter checks, including Appendix A, have their own [instructions and logs](logs/README.md).

The separate [public Lean check](endpoint-ci.md) proves the exact formula for $1\le n\le20$ and $n\ge300$. The certificate for 21 and the middle-range computations remain external to Lean. Neither process replaces an independent review of the written argument.
