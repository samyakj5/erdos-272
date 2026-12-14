# Replaying the private k=4 checks, edition 2

This archive is for internal mathematical review. Extract it into an empty
directory. Run these commands inside the extracted `agents/structure/four_packet`
directory, with Python 3.10 or later and g++ supporting C++17 on x86-64 Linux.
Python uses the standard library. Leave assertions enabled. Compile in the
extracted copy because the programs load shared libraries next to their sources.
The compiler commands can also be found in `build.tsv`. Apple Silicon users
need Homebrew LLVM together with LLVM's C API.

```sh
set -eu
python3 -IBu verify.py >verify.out
python3 -IBu smoke.py build 6 >build.out 2>&1
python3 -IBu smoke.py imports 4 >imports.out 2>&1
python3 -IBu replay.py plan >plan.out
python3 -IBu replay.py run --workers 25 --out fresh4 >progress.out 2>&1
python3 -IBu replay.py audit --out fresh4 >audit.out
```

The first command reconstructs all coverage tables and all checksums.
The second invokes the compiler. No package installation, external services
or downloads are needed. The mathematical tests are single-process jobs.

The full computation takes roughly 175 historical CPU-hours, before overhead
and machine differences. Plan for about 10 hours on 25 workers. Measured
historical times are used solely for job scheduling. The replay sorts by
decreasing duration and automatically resumes validated logs. Pass
`--part 0/3`, `--part 1/3`, and `--part 2/3` to three separate runners if
necessary. All shards can write to the same location as long as their indices
are distinct and the denominator agrees. Merge the numeric job logs before
auditing if using multiple hosts. A filtered audit is a subset check. Only a
successful unfiltered audit covers the whole index. To try a representative
subset, use `--ids 00002,02360-c14,02571,02877,02878,02977,04001-a04` on
the run command. This option takes job codes printed by the plan command.
A full replay then reuses these jobs.

The runner writes a `.pending` file for each unfinished job and renames it to
`.log` only after successful child exits and complete result checks. Repeating
the run command after an interruption retries pending jobs and rechecks
existing logs. The runner fails closed on an invalid completed log. Isolate
that file and retry its job code from the same archive to investigate.
Use a new empty output directory for independent verification and keep the
input tree unchanged.

## Coverage and checks

* `ranges.tsv` partitions each 22 ≤ n ≤ 299 and each case 1, 2, 3 by h.
  These cases do depend on the witness convention and on the branch lemmas
  described in the accompanying manuscript. Receipt verification is only
  bookkeeping. The mathematical proof of each pruning rule is also required.
  High h at n ≥ 70 is shared with separate companion arguments under
  `lg:high` and `prop:pairs-pre`. This archive checks the scope of that
  companion's retained summary and does not include its independent replay.
* `axes.tsv` and the three axes verifiers independently enumerate all axis
  tasks above the analytical threshold. Each expected geometry must return a
  successful status. The few empty ordinary cases are replayed separately.
  `arm.tsv` gives all surviving arm lengths, including singletons.
  For each driver `range*` the successful arms are grouped in consecutive
  runs. A long run is split by arm for load balancing.
* `pivots.tsv` lists inclusive runs of p for a fixed center c. The programs
  use zero-based indices and reflection. `replay_center.py` calls every
  assigned (n,h,c,p) separately and requires status 1. Some of these finish
  by a direct inequality before visiting any recursive nodes.
* `runs.tsv` is the unsplit process list with the original evidence locations.
  `replay.py plan` gives the actual partition of this list. For the largest
  ramp computations, `splitramp.py` copies the indexed ramp5 source and
  replaces just the two recursive calls of a binary staircase decision.
  A selector in [2^d, 2^(d+1)) fixes its first d binary choices, low bit
  first. A one-child reduction consumes no bit. Both children are explored
  after the leading one is reached. The audit requires every selector in that
  interval. A branch ending early is covered more than once. Use the unsplit
  command in `runs.tsv` for a direct cross-check.
* The geometry searches return counts by pruning rule and enforce one
  termination per box. Some trials have zero boxes when their analytical
  starting interval is empty. At n=61 the incomplete prefix `split61` is
  coupled to `close61`. Its second process checks every fresh unresolved leaf
  from the first process. No retained leaf is substituted.
* For concurrent tasks, separate Python processes keep the static native
  workspaces isolated. Nonzero exits, incomplete recursive searches,
  unexpected caps, failed summaries and missing required records all fail
  the fresh audit.

The `.sha256` files cover the selected sources, notes, historical outputs
and tables. Times and diagnostic progress lines are immaterial to the fresh
checks. `pack.py` names the precise members of this private release.

## Toolchain and portability

Check installed compilers with `python3 --version`, `g++ --version` and
`c++ --version` on Linux. The portable build runs the installed g++ or c++
C++17 driver, creating shared libraries for Python's ctypes. Check that
`c++` supports the same flags as g++ if it points to clang++. On Apple
Silicon check `/opt/homebrew/opt/llvm/bin/clang++ --version`. The Mac build
produces LLVM bitcode. Clang and the dynamic LLVM library should come from
the same installation. The Python wrappers default to
`/opt/homebrew/opt/llvm/lib/libLLVM.dylib`, overridable with `LLVM_DYLIB`.
No Go program is used by this packet. Other sections of the surrounding
project may require a separate installed Go toolchain, inspectable with
`go version`.

The first edition has SHA-256
`3d2079ac5537eb68c6d8fe60fe9fb499f346b3c899aa511637279afc77b32d12`.
Twelve of its tasks import a 60+ version of the arithmetic helpers on
smaller boards. Their guard can stop the process before it emits a
certificate. The second edition uses the same import selection as
the 42+ fern drivers already in the packet. The affected jobs are
01999 through 02005, 02010 through 02013, and 03230. The five native
sources in `agents/algebra/check42` have identical arithmetic to their
60+ counterparts. `portable.compare` checks equality after normalizing
the range assertions. Their Python wrappers use the corresponding
small-board guards too. No assertion is disabled.

The stored `runs.tsv` keeps the same original process list and each job
has the same code in both editions. Use `replay.py plan` for the complete
executable list with both the path partitions and the automatic small-board
selection. Use `python3 -IBu portable.py affected` to print the affected
codes and `python3 -IBu replay.py run --out fresh4 --workers 3 --ids
"$(python3 -IBu portable.py affected)"` to run these cases in isolation.
