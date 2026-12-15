# Public Lean checks for Erdős 272

The two checks have different conclusions. Both run manually on a clean Linux runner and use Lean 4.36.0, the nine pinned packages and the [published source inventory](../buildkits/Lean/endpoint-review-v2/SHA256SUMS).

## The linear-error theorem

[GitHub run 49543497638](https://github.com/samyakj5/erdos-272/actions/runs/49543497638/job/152538632778) **passed** on 15 December 2026, at [revision 4980f08](https://github.com/samyakj5/erdos-272/tree/4980f088b0bda98457ecc5360209d595136931de). It proves the asymptotic statement

$$t(N)-N^2/2=O(N) \quad (N\to\infty).$$

The [Lean proof](../buildkits/Lean/endpoint-review-v2/Strong.lean) obtains the estimate from the eventual equality. The job checks the definitions and theorem signature against the [pinned Formal Conjectures source](../buildkits/Lean/endpoint-review-v2/source-272.lean.txt). It then builds all 67 local modules needed by `Strong`, checks the type, runs `#print axioms`, and runs `leanchecker --fresh --verbose Strong`. The last command replays the declarations and their imports in an empty Lean environment. The printed dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The [build and replay output](linear-error-log.txt) retains the 67 source and interface digests, Lean output and final status. It omits GitHub's line prefixes and trims trailing whitespace. Each tab-separated module entry gives the module name, the SHA-256 of the source, the SHA-256 of the exported interface and the build time in seconds.

To rerun the [driver](../examples/linear_error.py), use a new Linux checkout with the dependencies in [the setup instructions](lean.md). No supplementary archives are needed for this theorem. The following commands assume the external libraries have already been built.

```bash
set -euo pipefail
ulimit -s 65536
cd buildkits/Lean/endpoint-review-v2
python3 -ISBu ../../../examples/linear_error.py --jobs 3 --out ../linear-build
```

The [manual workflow](https://github.com/samyakj5/erdos-272/actions/workflows/linear-error.yml) includes the installation step. It checks the SHA-256 of the Lean distribution and each dependency revision. The previously published middle calculations play no role in this result.

## Exact values at the two ends

[GitHub run 49595510452](https://github.com/samyakj5/erdos-272/actions/runs/49595510452/job/152817911584) **passed** on 15 December 2026, at [revision d1b9cd8](https://github.com/samyakj5/erdos-272/tree/d1b9cd80e2f2b0afb2ae877773c7cbf0ee44bcfc). All 22 jobs succeeded. Together they built all 9,277 modules from source and checked the exact maximum for $1\le N\le20$ and $N\ge300$.

The [printed statements](ci-endpoints/PrintEndpoints.txt) show four axiom lists, each containing only `propext`, `Classical.choice` and `Quot.sound`. All [16 axiom checks](ci-endpoints/Audit.txt) passed. Each line of the [module record](ci-endpoints/modules.tsv) gives the name, SHA-256 of the source and exported interface, and elapsed build time in seconds. The [receipt](ci-endpoints/receipt.json) records the workflow revision, job, artifact digest and individual file digests.

The [endpoint workflow](https://github.com/samyakj5/erdos-272/actions/workflows/endpoint-check.yml) targets `Conjectures.Erdos272.erdos_272_outer_20_300` and the [bridge](../buildkits/Lean/endpoint-review-v2/OuterBridge.lean). Its statement requires $1\le N\le20$ or $N\ge300$. The [commands](../examples/PrintEndpoints.lean) also print the linear-error theorem and the equivalence identifying the remaining interval.

The [build driver](../examples/endpoint_ci.py) determines the work as follows.

1. Verify the four Lean source archives, the 9,288 inventory entries and the source statements. Reconstruct the project import graph from the files. Require that all 9,277 modules are reachable from `OuterBridge`. The separate `Audit.lean` and the printer do not contribute modules.
2. Build the 1,287 shared prerequisites once. These are dependencies with multiple users and everything they import. Removing them leaves each remaining module with at most one user.
3. Retain the 126 modules joining the branches and the statement bridge for the final job. Distribute the other 7,864 modules among 20 jobs. Each runner takes a share of the work for 1–19, 20 and 300 onward. The labels `upper`, `small` and `twenty` identify the existing workflow slots. The driver compiles the $N=20$ certificates one at a time on each runner. A check requires the assignments to be disjoint and exhaustive, with every prerequisite available at the step that uses it.
4. For each job verify the workflow run, revision, module set, source hashes and object hashes. Only the project's own outputs from this run pass between jobs. The shared prerequisites include the files needed to evaluate tactics. Each branch exports the public Lean interfaces for the concluding imports. All declarations in the branch have already been compiled from source in that job.
5. Compile the remaining modules. Lean's module setup names the imported interfaces. It leaves each import list in the original source. Match all 9,277 module records, run [the 16 checks](../buildkits/Lean/endpoint-review-v2/Audit.lean), print four theorem types and require the three standard dependencies for each.

The endpoint workflow establishes a clean source build and the printed axiom lists. The [separate release procedure](lean.md) also asks Lean to replay the entire imported environment from scratch. To reproduce the source build on one machine without passing interfaces between jobs, use the [single-machine driver](axioms.md).

In [the first run](https://github.com/samyakj5/erdos-272/actions/runs/49544808672), GitHub lost contact with the two runners assigned to $N=20$. The shared prerequisites and the other 18 branches passed. The final job did not run. The revised split keeps the same sources and shared prerequisites. Each new run rebuilds all its project modules from source.

The [separate kernel replays](range-replays.md) for the two ranges passed using earlier builds. These checks took place outside GitHub Actions.

Neither endpoint establishes the equality at $21\le N\le299$. See the [numerical logs](logs/README.md), [argument for the case partition](coverage.md) and [verification record](status.md) for that range.
