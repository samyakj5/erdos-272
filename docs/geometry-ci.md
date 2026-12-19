# Public check of the certificate and geometric comparisons

The [workflow](../.github/workflows/geometry-replay.yml) is manual and read-only. See the [driver](../examples/replay_ci/geometry.py) and [archive checks](../examples/replay_ci/records.py). It runs the following groups from the [log index](logs/README.md) on clean Linux runners.

| Group | Calculation | Required result |
| --- | --- | --- |
| [02](small.md) | Certificate at 21 and common-pair cases at 22–24 | Size 216, 23,220 intersections, 791 ordinary roots, 3,016 tail cases, root 166 separately, then 38 fresh native checks |
| [03](prices.md) | Shared pair and price calculations | Anchored prices at 53, 59 and 69, seven supplements, iteration counts 12,997, 1,526 and 2,753 |
| [05](geometric.md) | Middle geometry | 42 selected tests, 499 and 296 commands, 1,917 and 531 alternatives, 5,869,948 and 587,866 boxes |
| [06](mixed.md) | Common five-set supplement | 41 boards, 20,599 boxes and the pinned per-board digest |
| [09](upper-groups.md) | Upper geometry | 256 groups, 8,994 primary codes and 13,260,783 boxes |

The 21-point job downloads the two certificate archives from [v3.7.2](https://github.com/samyakj5/erdos-272/releases/tag/v3.7.2). It checks their sizes, both SHA-256 digests and every file before compiling the verifiers. No Lean archives are needed for this job.

The build job verifies the plans and compiles the libraries once. A separate digest binds the build to its consumers. The two middle schedules are split into 24 lists using the earlier box counts for load balancing. Every invocation is recomputed with the released line selector. The join checks the actual ordered lines, including box counts, against the reference for each index, and runs both full input readers. Upper geometry uses the release driver's 32-way partition, four parts per machine. Its original unfiltered check receives the complete collection of raw logs and JSON receipts. Only three specified groups use the accelerated path.

Inspect the final audit and the attached logs. Missing, overlapping or unexpected output fails the join. The check does not extend the common-pair conclusion to arbitrary families on 22–24, certify the written reductions or constitute a Lean proof of the middle range.
