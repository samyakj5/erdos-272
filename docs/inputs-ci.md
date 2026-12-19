# Checking the hypotheses of the coverage argument

The [manual Lean workflow](../.github/workflows/coverage-lean.yml) tests a reduction for boards $22\le n\le299$. See the [coverage note](coverage.md) for the mathematical definitions, [CoverageInputs.lean](../examples/CoverageInputs.lean) for the new theorem and [ReleaseRanges.lean](../examples/ReleaseRanges.lean) for the integer ranges. The [numerical runs](numerical-ci.md) address a separate part of the proof.

## What to inspect

Write $S(n)=\binom n2+\lceil n/4\rceil$. In Lean, §3 uses $1+\lfloor(n-1)/4\rfloor$ for the ceiling on positive boards. Assume that an admissible family on the board has more than $S(n)$ members.

1. The [common-point theorem](../buildkits/Lean/endpoint-review-v2/Conjectures/Erdos272/Star.lean#L142) rules out a common point. Choose $c$ with largest minimum avoider size $h$, then another point $u$ with largest remaining minimum $k$. The [second-point lemma](../buildkits/Lean/supplement/Lean272/MiddleGoal.lean#L25) puts $u$ on the board, even if the initial abstract choice was outside it.
2. The [height bound](../extensions/LeanNext/HeightConclusion.lean#L91) supplies an avoider of size at most $1+\lfloor n/2\rfloor$ for each point. [StarExtraJoin.pairs](../extensions/LeanNext/StarExtraJoin.lean#L51) discharges the second-minimum-two case in [MiddleBridge.preliminary](../extensions/LeanNext/MiddleBridge.lean#L32). Together with [TwoPairs](../buildkits/Lean/supplement/Lean272/TwoPairs.lean#L61), this gives at most one member of size at most two and $3\le k\le h\le 1+\lfloor n/2\rfloor$. The theorem `PublicCoverage.necessary` takes no pair or height estimate as a hypothesis.
3. The [frame](../buildkits/Lean/supplement/Lean272/MiddlePartition.lean#L51) records the actual witnesses, a common interval pivot and the required orientation. `PublicCoverage.counterexample` selects the original family or its reflection with the same cardinality. When $k\ge4$ the [existence argument](../buildkits/Lean/supplement/Lean272/MiddlePartition.lean#L97) and `unique_label` give exactly one alternative for these witnesses. In particular an intermediate intersection is in the first alternative even when it cannot be split.
4. At $k=3$ the [existing theorem](../extensions/LeanNext/ADJointLowerEnd.lean#L58) rules out $n\ge82$. The surviving cases must enter the size-three rows. For $n\ge100$ the larger cases obey the [additional filters](../extensions/README.md), including the [large-minimum threshold](../extensions/LeanNext/FixedBridge15Top.lean#L63) and the [height threshold](../extensions/LeanNext/LargeHeightLabelFastComplete.lean#L86).
5. `ReleaseRanges.complement` takes the five columns of the [height proposition](../paper/tex/large.tex#L1570) and four clauses of the [large-minimum proposition](../paper/tex/large.tex#L2323). It proves in both directions that being outside their union is equivalent to falling into the five size-four rows or the three size-five/six rows in [§9](../paper/tex/coverage.tex#L4).

**Limit of the result.** In step 5, `High` and `Large` are predicates on integers. The theorem includes these cases as routes a hypothetical counterexample might take. It does not assert the family bound throughout those predicates. In particular the formal height cap in step 2 is weaker than the collection of bounds in §6. The written estimates for the cases and their connections to the numerical programs still require review. The certificate at 21 is separate.

## Public build

Two [single-runner attempts](https://github.com/samyakj5/erdos-272/actions/runs/50500813495) stopped when the runner shut down. The [split build](../examples/coverage_parts.py) uses the same Lean sources and divides their dependency graph into disjoint sets. Each stage imports the checked results of the preceding stages.

| Stage | Newly compiled modules |
| --- | ---: |
| Shared dependencies | 327 |
| Prices, triples and height in parallel | 192 + 423 + 341 |
| Pairs and further filters in parallel | 260 + 239 |
| Remaining library | 76 |
| ReleaseRanges and CoverageInputs | 2 |
| Total | 1,860 |

Each job checks the source revision, toolchain and manifests. A handoff records the hash of each input archive and each compiled file, including private declarations. The final job checks the exact list of modules and all seven handoffs before running the axiom and kernel checks. Its `coverage-inputs` artifact includes `parts.json`. Compare those hashes with the `Packed` lines from the seven producers.

## Reproduce on a clean Linux machine

Use a fresh checkout of the run's commit. The scripts need Python 3.11 or later, Bash, Git, curl, tar and zstd on x86-64 Linux. The installer fetches Lean 4.36.0 and the external dependencies at the pinned revisions. Only the external libraries use a package cache. No previously compiled project objects are used.

```bash
set -euo pipefail
ulimit -s 65536
work=$(mktemp -d)
python3 -ISBu examples/coverage_ci.py prepare "$work/inputs"
(
  cd buildkits/Lean/endpoint-review-v2
  bash ../../../examples/install_lean_ci.sh "$work/tools" "$work/inputs/mathlib.txt"
)
export PATH="$work/tools/bin:$PATH"
python3 -ISBu examples/coverage_ci.py check "$work/inputs"
```

The [driver](../examples/coverage_ci.py) verifies the three source manifests. It reads one module from the first [Lean source archive](https://github.com/samyakj5/erdos-272/releases/tag/v3.7.2), checking both hashes. To use a local copy, add `--archive /path/to/erdos-272-lean-01.tar.gz` to the prepare command. The check builds 1,860 modules, verifies their hashes against the build record, prints [17 statements and their axiom dependencies](../examples/PrintCoverage.lean), runs the [extension audit](../extensions/AuditExtensions.lean) and invokes `leanchecker --fresh --verbose CoverageInputs`. Require the complete run to exit successfully.

The output directory `$work/inputs/report` contains the module list, axiom lists, audit output, kernel log and receipt. The only permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.
