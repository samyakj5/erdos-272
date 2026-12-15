# Axiom report for the endpoints

On 15 December 2026, Lean 4.36.0 printed the types and axiom dependencies of four declarations from an earlier Linux build. The [input](../examples/PrintEndpoints.lean) and [complete output](print-endpoints.txt) are included. Each list contains only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | What its type says |
| --- | --- |
| `Conjectures.Erdos272.erdos_272_outer_20_300` | The indexed maximum is $\binom n2+\lceil n/4\rceil$ for $1\le n\le20$ or $n\ge300$. |
| `Erdos272.outer_value_20_300` | The same endpoint values hold for the [adapted problem definitions](../buildkits/Lean/endpoint-review-v2/Definitions.lean). |
| `Erdos272.erdos_272.variants.szabo_strong` | $t(n)-n^2/2=O(n)$ as $n$ tends to infinity. This uses the [eventual equality](../buildkits/Lean/endpoint-review-v2/Strong.lean) and requires no middle-range assumption. |
| `Erdos272.remaining_values_21_299` | Equality for all positive integers is equivalent to equality on $21\le n\le299$. The equivalence alone does not establish either side. |

The archived build's 9,269 module source digests matched the release. The outer theorem and the statement bridge were then built with the matching sources. This output inspects compiled declarations. The clean source rebuild and the fresh kernel replay have separate checks. A printed axiom list alone cannot establish the provenance of a compiled file.

## Reproduce the printout

Prepare the [Lean dependencies](lean.md) and extract the public release. In the endpoint directory, after building the project and its bridge as in the [verification instructions](lean.md), point the Lean search path to the directory containing the freshly built `OuterBridge.olean`. Use the same build throughout. The example below requires exactly one bridge directory in the working copy.

```bash
set -euo pipefail
cd buildkits/Lean/endpoint-review-v2
shopt -s nullglob
bridges=(bridge.*/OuterBridge.olean)
test "${#bridges[@]}" -eq 1
cp ../../../examples/PrintEndpoints.lean "${bridges[0]%/*}/PrintEndpoints.lean"
lake env bash -euc '
  export LEAN_PATH="$PWD/$1:$LEAN_PATH"
  lean --version
  cd "$1"
  sha256sum PrintEndpoints.lean
  lean -j1 -DautoImplicit=false -DwarningAsError=true PrintEndpoints.lean
' _ "${bridges[0]%/*}" | tee endpoint-axioms.txt
```

Compare the four theorem types and the four dependency lists with [the log](print-endpoints.txt). The Lean version string can vary between platforms. For another route, the [source driver](../examples/lean_from_source.py) builds the project directly with Lean without emitting C. From the same endpoint directory, with all external imports already provisioned and an unused output path, run

```bash
set -euo pipefail
ulimit -s 65536
python3 -ISBu ../../../examples/lean_from_source.py --jobs 4 --out ../proof-output | tee endpoint-source.log
```

It checks the pinned source inventory and package revisions, creates a new directory for project objects, compiles every endpoint module and the bridge, runs `Audit.lean`, and prints the four dependency lists. The project search path excludes prior project builds. Allow ample memory, disk space and time. The command checks the declarations during elaboration. The additional `leanchecker --fresh --verbose OuterBridge` in [the release procedure](../buildkits/Lean/endpoint-review-v2/verify_bridge.sh) replays the imported environment from scratch.
