# Optional parallel verification for boards 150–299

Use this directory alongside the plain numerical kit. The commands below call them `parallel` and `high150` respectively. All commands start in their common parent. This directory adds a disjoint schedule for the geometric phases only. The ordinary kit still supplies the mathematical programs and all inputs. Standard CPython 3.11+ with assertions suffices for the independent Python path.

## Choose the scope

The archived comparison covered every scheduled interval. Of the 266 geometric jobs, ten were already run in Python and the other 256 used native routines. For an independent check of just the latter, select `--scope prior-native --mode python`. For a complete new calculation select `--scope all --mode python`. The two scopes overlap. Choose just one for a run. The nongeometric tables and reductions can be checked separately by the plain kit's `tables`, `high`, `contacts`, `special` and `small` phases. Do not also run its `early`, `late` or `all` phases on the same schedule.

| Scope | Early jobs | Early intervals | Later jobs | Archived boxes |
|---|---:|---:|---:|---:|
| prior-native | 207 | 2,758 | 49 | 12,554,655 |
| all | 212 | 2,896 | 54 | 13,266,656 |

The first range is 150–257. Each job keeps a single solver and option set and uses the zero-based list form `recheck.py --group`. The public `--line` option is one-based. Up to 35 consecutive entries of a solver list are combined, closing a group before 48,000 historical boxes would be exceeded unless a single entry is larger. The resulting groups are the original replay units. The second range is 258–299. It keeps the 34 trials through 279 and separates 20 certificate bands on 280–299. Each of the last three certificate programs accepts exact inclusive board and second-minimum bounds. The 54 later jobs jointly cover 4,216 grouped choices exactly once.

## Plan, run and verify

```sh
python3 -IB high150/check.py
python3 -IB parallel/schedule.py plan high150 --workers 16 --scope prior-native
```

The plan lists the zero-based worker number, number of jobs, weight and ordered job names. The positive integer weights in `weights.tsv` are rounded historical work estimates, with the earlier engine recorded in the second column. The longest estimated tasks are placed first on the least-loaded worker. The weights affect only scheduling. CPU and memory limits are set by the operator. The worker count is a partition parameter and does not itself start processes.

In an isolated local run with 16 assigned slots, submit indices 0 through 15 once each. The following shell loop is one way to do that on a host where those slots are available. For individually allocated workers, invoke just the inner command with its assigned index. Use a single fresh results directory shared by all slots.

```sh
set -e
for i in $(seq 0 15)
do
    python3 -IBu parallel/schedule.py run high150 --workers 16 --scope prior-native --mode python --index "$i" --results compare &
done
wait
python3 -IB parallel/schedule.py check high150 --workers 16 --scope prior-native --mode python --results compare
```

For a new full run replace both scope arguments with `all` and choose a fresh results directory. Keep the same worker count, kit and engine throughout a run. The final check requires all expected receipts, including after any worker error. A completed job can be rechecked by its worker without starting that solver again. An incomplete log blocks reuse. Preserve failed outputs for diagnosis. Do not remove a log while its worker may still be active.

Each successful job has a transcript and a receipt recording its command arguments, input manifest digests, mode, output digest and new box count. The checker parses the transcript again. Each ordinary early row must have the expected index, solver, endpoints, branch and pair flag. The specialized ten-point sweeps must report a successful cell and zero failures. Later jobs require exact range coverage with multiplicity one, a zero-failure trial and equality between the worker's total and its cell counts. This is important for programs that can report a surviving cell with exit status zero. Add `--strict` to the final check to require the historical early box count for each interval and the historical aggregate totals for each board range. A changed count warrants review even if a different subdivision gives a complete proof.

## Optional native routines

The plain Python comparison provides an independent path for the accelerated cases. For a separate speed-oriented run, use the original accelerator sources in `native`. This option requires 64-bit Linux and a C++17 compiler and runtime supporting the undefined-behavior sanitizer. The preparation program takes a clean numerical kit and a new destination. It refuses to replace an existing destination. It copies only the listed files of the numerical kit into that working directory, installs the eleven additional source files there, then builds seven local shared libraries. It uses the same flags and fixed-seed comparisons as the earlier accelerator plan. No machine binaries are included here.

```sh
python3 -IBu parallel/prepare.py high150 high150-local
python3 -IB parallel/schedule.py plan high150-local --workers 16 --scope all --mode fast
```

Use the same worker and check commands as above, replacing `high150` with `high150-local`, `--mode python` with `--mode fast`, both scope arguments with `all`, and the result directory with a fresh one. The Linux option adds `--boost` on the first range and `--side` on the second. The checksums of the locally built libraries are part of every native receipt. All workers in a run must use the same build. The random comparisons test implementation agreement on sampled inputs. They do not establish equality on every mathematical input. Use the Python path to remove dependence on that agreement.
