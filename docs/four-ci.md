# Public replay of the four-point cases

The [manual workflow](../.github/workflows/four-replay.yml) covers groups 10 and 11 in the [release log index](logs/README.md). The calculations run on fresh Linux x86-64 machines. See [the driver](../examples/replay_ci/four.py) and [the file checks](../examples/replay_ci/records.py). An owner can dispatch it from the Actions tab on main. For the single-machine version see [the release driver](../buildkits/four_release.py).

## What the jobs check

1. Compare the buildkit inventory with the pinned v3.7.2 inventory and hash every checked-out buildkit input. Build the shared libraries from source, check imports and regenerate the complete ordered plan. The build job publishes the SHA-256 of the native archive as a separate job output. Each consumer verifies that digest, every member and the list of compiled objects.
2. Allocate the 9,813 ordinary commands to 48 disjoint lists. The release timings determine load balancing only. Each worker starts without any previous numerical output. It uses the original edition-three scheduler with an explicit list of identifiers. Each start must match its planned command, and each command must finish successfully exactly once. A resumed job fails this check.
3. Run the independent common comparison and the guarded SPARK diagnostic from source. The common comparison must cover 2,448 runs and 222,876 boxes with no difference in paths. For SPARK, check all 7,295 placements for an uninitialized read and for integer overflow in the two diagnostic additions.
4. On an otherwise empty output directory, run the released guard for 04180 with exclusive access and check the installed hard link. Check that the other receipts cover precisely the remaining identifiers. Both unfiltered release audits run on all 9,814 receipts. Only the single-host progress check is replaced, by validation of all the individual scheduler transcripts against the same plan. Finally compare each guarded SPARK count against the ordinary calculation for that placement. The total must be 10,021,208 nodes.

The [saved archives](ci-numerical/four.zip) preserve the raw four-point output from the [successful run](https://github.com/samyakj5/erdos-272/actions/runs/50498846263/job/155969626453). The final artifact contains the schedule, build and dispatch logs, full audit, receipt index and guard evidence. Each packet binds the files to the same GitHub run and revision. A green matrix without a successful final audit is insufficient.

These checks address the numerical claims in these two groups. The mathematical reductions and the separate high-height bounds still need to be read alongside them.

## Reading the saved outputs

From the repository root, run the following with Python 3.11 or later. Use a clean checkout so the four-point source inventory contains only the expected files.

```bash
python3 -ISB examples/read_four_ci.py
```

The [reader](../examples/read_four_ci.py) verifies the archived reports and their index, checks the four-point source hashes and reconstructs the ordered worklist. It applies [replay.check](../buildkits/fourKit/agents/structure/four_packet/replay.py#L140) and [strict4.compare](../buildkits/fourKit/agents/structure/four_packet/strict4.py#L142) to each log. The checks depend on the calculation. For instance, the center checks match placements and node totals. The guarded calculation must agree with the archived counter dictionaries on all eleven arms.

This reads the numerical record in memory. It never runs code from the ZIP files. The full GitHub audit also checks the live directories, process exits, binary hashes, exclusive installation of the guard and the two unfiltered audits. Those steps require the original run environment or a fresh replay.
