# Size-six pivot checks on 31–53 positions

Use a fresh writable copy on 64-bit Linux. You need Python 3.11 or newer, Bash, GNU core utilities and a C++17 compiler named `c++` with the undefined-behaviour sanitizer runtime. The working filesystem must allow running compiled programs. Allow several hours for the serial calculation. Keep Python and C++ assertions enabled.

Run from the release root in Bash.

```bash
set -euo pipefail
(
  cd buildkits/k6PreKit
  ulimit -s 65536
  sha256sum --strict --check SHA256SUMS
  python3 -IBu run_pre6.py
)
```

The driver creates `fresh/` and builds shared libraries beside their loaders. It recomputes the two rank lists, the shape and tariff checks, and one solver result per reflected pivot in each applicable range. Each pivot transcript must match its supplied reference after dropping the final timing field from trial and PASS lines. The driver also checks the budgets, the sampled trial records and every terminal result.

For 31–34 the common-pair hypothesis gives 66 pivots. For 35–53 the rank argument requires minimum size six and no proper split of an intersection of two to four points. It gives 423 pivots, 583 rectangles and 503 leaves. The separate short-or-split test covers 423 pivots when both avoidance parameters are six. Its selector 10 combines the relevant witness cases. Both comparisons are required. The higher-threshold common-pair reserves, endpoints and 710-key schedule have separate checks.

Accept only a zero exit with this final line.

```text
PASS 66 common-pair pivots, 423 rank pivots, 423 short-or-split pivots
```
