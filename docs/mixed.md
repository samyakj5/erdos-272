# Common five-set comparison

This supplement checks the first witness alternative with both minima equal to eight on boards 66 through 103, 105, 106 and 109. Run it alongside the separate full middleCore verification. It uses only the shared source inventory, Python files and selector plan from `buildkits/middleCore/`. It takes no previous results as input.

Use Bash and 64-bit CPython 3.11 or later on 64-bit Linux with a writable temporary directory. The standard library suffices. Allow a 64 MiB stack. From the release root run

```bash
ulimit -s 65536 && python3 -IBu buildkits/mixed/replay.py
```

The driver checks input hashes, resolves plan token 81 on each board and runs each comparison in plain Python. It verifies the individual counters and combined totals. Require exit status zero and both final lines below. A partial sequence of board successes is incomplete.

```text
COMMON5 RECORDS 760ed7d667ba06166fc06e5af42a7db78688257acbdcabd6fa7971c131795f95
COMMON5 COMPLETE 41 boards 20599 boxes
```
