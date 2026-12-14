# Four-point verification

Use x86-64 Linux, CPython 3.11 or later with assertions enabled, a POSIX shell, GNU sha256sum and C++17 compilers available as g++ and c++. Keep one clean Python installation on one host throughout. Use a fresh writable extraction on a case-sensitive filesystem supporting hard links and colons in filenames. Avoid symlinks and whitespace in the absolute path.

Start at the release root. Choose the worker count for the available memory and CPUs. The historical schedule totals about 175 CPU hours. Use one dispatcher. On Linux use the supplied build and import steps. Leave the optional Darwin accelerator disabled. Keep any redirected output outside fourKit.

~~~sh
set -eu
cd buildkits
sha256sum --quiet -c fourKit.sha256
python3 -IBu four_release.py common
python3 -IBu four_release.py run --workers 4
cd fourKit/agents/structure/four_packet
python3 -IBu fresh4.py audit
~~~

The common check covers boards 70–181. The main command runs the guarded third edition, including the retained-input checks, builds, fresh arithmetic and full audit. The adapter keeps each parallel progress line intact. Use this sequence in place of older dispatch examples inside the packet.

Require zero exit from every command and all of the following results.

* The independent common check reports 2,448 runs, 222,876 boxes and zero different paths. The comparison checks the recorded counters by key. It does not compare a chronological trace of every branch.
* In `fresh4-traces/progress.out`, 9,813 jobs pass and only the precomputed guarded job 04180 resumes. Job 03230 uses the portable routine. Job 03229 closes all 15 leaves from its own 6,655-box subdivision.
* In `fresh4-traces/audit.out`, the seven Grid70 lines cover 1,380 vectors and 171,344 inequalities with nonnegative minimum slack. The unfiltered audit reports 9,814 passes and completes without missing or failed jobs.
* Both the main run and the final audit print `PASS guarded third-edition local arithmetic, 9814 receipts, index SHA256` with the same digest. Keep the result directories at the original path for rechecking.

The high-avoidance and preliminary pair proofs and the SPARK diagnostic require separate checks.
