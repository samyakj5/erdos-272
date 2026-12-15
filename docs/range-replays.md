# Kernel replays of the two ranges

The two entries below are separate checks of the exact value $t(n)=\binom n2+\lceil n/4\rceil$. Each used Lean 4.36.0 on Linux and ran `leanchecker --fresh` on a previously compiled set of modules. The checker starts with an empty environment and replays the declarations, including imports. These were internal checks.

| Range | Module replayed | Project modules in the range | UTC start | UTC end | Result |
| --- | --- | ---: | --- | --- | --- |
| $1\le n\le20$ | [ArchivedSmall](../examples/ArchivedSmall.lean) | 5,048 plus the displayed wrapper | Dec 14, 22:47:39 | Dec 15, 12:51:15 | Passed |
| $n\ge300$ | `Conjectures.Erdos272.ThreeHundred` | 4,288 | Dec 14, 01:04:55 | Dec 14, 22:41:03 | Passed |

All dates are in 2026. The two sets of project modules share 67 modules, giving 9,269 distinct source files. We checked each source digest against the [release inventory](../buildkits/Lean/endpoint-review-v2/SHA256SUMS) and the earlier compiler record. The [small-board inspector](../examples/InspectSmall.lean) checks the results through 19 and at 20, and their combination. The [large-board inspector](../examples/Audit300.lean) also tests the full indexed statement at the cutoff 300. The five axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Reading the evidence

The [transcript](range-replays.txt) gives each record preceded by its SHA-256 digest and name. The small-board run ends with exit code 0. The large-board runner wrote `PASS kernel-300.log` only after the checker returned successfully, then recorded `VERIFIED`. The transcript includes the three input files above. Its SHA-256 is `8eafcdb78b0b3ee4494f521c46123c5b2f419e034bee308e877af9fc9a67f351`.

The line `FAILED join-outer.log` in the first record is the result of looking up an earlier failed attempt to combine the ranges. The last record, `earlier-join.txt`, gives that failure in full. An earlier file had already declared `Conjectures.Erdos272.erdos_272_outer`. The [release source](../buildkits/Lean/endpoint-review-v2/Conjectures/Erdos272/Outer.lean) uses the distinct name `erdos_272_outer_20_300`. The [axiom report](axioms.md) shows the resulting statement. Neither separate replay uses the failed combined file.

The [public source build](endpoint-ci.md) checks the join and its correspondence with the problem statement. The [full release check](lean.md) also requires `leanchecker --fresh --verbose OuterBridge` in one process. These two entries do not certify that run. The written argument and the [numerical calculations](logs/README.md) for $21\le n\le299$ are separate.

## Reproducing the two checks

Use a new copy of the project with the [source build](axioms.md) completed in `buildkits/Lean/proof-output` and the pinned libraries in `.lake/packages`. The three example files here are in the current repository. Run the following from the repository root. The checks can take many hours. Save the console output and exit status.

```bash
set -euo pipefail
ulimit -s 65536
cd buildkits/Lean/endpoint-review-v2
export LEAN_NUM_THREADS=1
obj="$(realpath ../proof-output/obj)"
test -s "$obj/Conjectures/Erdos272/Twenty.olean"
test -s "$obj/Conjectures/Erdos272/ThreeHundred.olean"
dir="$(mktemp -d "$PWD/ranges.XXXXXXXX")"
cp ../../../examples/{ArchivedSmall,InspectSmall,Audit300}.lean "$dir/"
libs="$(python3 -ISB - <<'PY'
from pathlib import Path
from runpy import run_path
import contextlib, os, sys
driver = run_path('../../../examples/lean_from_source.py')
with contextlib.redirect_stdout(sys.stderr):
    paths = driver['packages'](Path('.lake/packages').resolve())
print(os.pathsep.join(paths))
PY
)"
export LEAN_PATH="$dir:$obj:$libs"
cd "$dir"
lean --version
lean -j1 -DautoImplicit=false -DwarningAsError=true -o ArchivedSmall.olean ArchivedSmall.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true InspectSmall.lean
leanchecker --fresh --verbose ArchivedSmall
echo 'Small range passed'
lean -j1 -DautoImplicit=false -DwarningAsError=true Audit300.lean
leanchecker --fresh --verbose Conjectures.Erdos272.ThreeHundred
echo 'Large range passed'
```
