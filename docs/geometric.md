# Middle-board geometry and prices

Use a clean, case-sensitive 64-bit x86 Linux filesystem with space for new outputs and permission to load locally compiled shared objects. Use Bash, GNU coreutils, CPython 3.11 or later with assertions enabled, and GNU-compatible `c++` with C++17, 128-bit integers and the undefined-behavior sanitizer runtime. Keep the bundled directory layout, including both copies of the arithmetic inputs.

First complete the [shared pair and price checks](prices.md) once. This supplies the 69-point prices and seven additional checks. In the resulting `pairs-output/additional/small_threshold.log` check 12,997 fixed-pair iterations and 1,526 and 2,753 additional iterations at thresholds eight and nine.

From the release root, with a new output directory, run

~~~bash
set -euo pipefail
ulimit -s 65536
(cd buildkits && sha256sum --strict --quiet -c middleCore.sha256)
(cd buildkits/middleCore && python3 -IBu verify.py --fresh ../../geometry-new)
~~~

Require each command to exit zero. The serial geometry verifier rebuilds the libraries, checks 42 price and implementation tests and compares both ordered plans. Require these last lines in `geometry-new/prices.log`, `core.log` and `nine.log` respectively.

```text
Regenerated 42 tests
Recomputed 499 invocations covering 1917 choices
Recomputed 296 invocations covering 531 choices
```

Require the final message `Both plans and all selected arithmetic checks reproduced`. An interrupted run is incomplete. The separate common-five check for 41 size-eight first-alternative assignments remains necessary.
