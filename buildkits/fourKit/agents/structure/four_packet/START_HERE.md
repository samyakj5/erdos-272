# Private four-point audit, edition 3

Read this before the archived second edition instructions. This edition adds
a **required mathematical check** on the registered ordinary interval prices,
including nearly full unions in the search at 48 ≤ n ≤ 69. It also enables
two integer accelerators from the archived source. All previous inputs, job
identifiers and traces are unchanged.

Extract in an empty directory, with no earlier compiled files or logs.
Use an installed Python 3.10 or later, as a single executable throughout a
fresh replay. Keep assertions on. On x86-64 Linux use installed g++ and
c++ supporting C++17. For Apple Silicon use Homebrew LLVM and the setup
in the archived README. No Go tools are needed in this packet.

```sh
set -eu
cd agents/structure/four_packet
python3 -IBu verify.py >verify.out
python3 -IBu smoke.py build 6 >build.out 2>&1
python3 -IBu smoke.py imports 4 >imports.out 2>&1
python3 -IBu edition3.py plan >plan.out
python3 -IBu edition3.py run --workers 25 --out fresh4 >progress.out 2>&1
python3 -IBu edition3.py audit --out fresh4 >audit.out 2>&1
```

The final command always runs the supplemental check, then requires the
indexed outputs. On each machine or Python version used to generate outputs
run `python3 -IBu grid70audit.py` with that interpreter as well. The archived
`replay.py audit` only checks the indexed outputs. Its success alone does
not cover the additional inequalities. The expected supplemental output
includes 1,380 price vectors and 171,344 inequalities. On the reference
Mac and Linux runs the minimum integer slack was 61,332. The certificate
requires nonnegative slack. Some solvers may propose different valid prices.

The schedule and controls in README.md apply to edition3.py. An isolated
subset audit does not prove the full claim. The optional `--reference`
on plan or run disables the two additional speed flags on 171 tasks.
The optional `--crosscheck` evaluates both native and reference methods
at every distinct input of these accelerators and checks equality. This
can be much slower. The original flags, `--reference`, and accelerated
logs are interchangeable for the same job. No previous outputs are used as
computed results in an empty fresh directory. A simultaneous replay by
several schedulers requires disjoint jobs and compatible Python versions.

The sources in edition 2 have SHA-256 indexes checked by verify.py.
The supplemental sources and this text are checked by edition3.py against
supplement.sha256. Ledger counts and scope are unchanged. The companion
results in the other manuscript sections, including the high-avoidance
argument for n ≥ 70, require their own verification.
