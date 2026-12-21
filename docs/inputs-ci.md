# Checking the hypotheses of the coverage argument

The [manual Lean workflow](../.github/workflows/coverage-lean.yml) tests a reduction for boards $22\le n\le299$. See the [coverage note](coverage.md) for the mathematical definitions, [CoverageInputs.lean](../examples/CoverageInputs.lean) for the new theorem and [ReleaseRanges.lean](../examples/ReleaseRanges.lean) for the integer ranges. The [numerical runs](numerical-ci.md) address a separate part of the proof.

## Public result

**[All ten replay jobs](https://github.com/samyakj5/erdos-272/actions/runs/50623428542) and the [final proof check](https://github.com/samyakj5/erdos-272/actions/runs/50623428542/job/156496654549) passed.** The final job finished at 2026-12-21 02:41:12 UTC on revision [`f80d83a`](https://github.com/samyakj5/erdos-272/commit/f80d83af760ef09dd784548e6d744e7d941e3ba3). Lean checked that a family exceeding Szabó’s bound on 22–299 must enter one of the stated cases, after reflection if needed. The argument still relies on written upper bounds within those cases and on the [external calculations](numerical-ci.md#saved-audit-results). The certificate at 21 is separate.

* The [build job](https://github.com/samyakj5/erdos-272/actions/runs/50623428542/job/156205984508) verified [33 earlier builds](ci-coverage/producers.json) covering 1,858 modules. It recompiled `ReleaseRanges` and `CoverageInputs`. All ten jobs then used [the same compiled files](ci-coverage/replay/objects.json). GitHub lost contact with the first [interval1 runner](https://github.com/samyakj5/erdos-272/actions/runs/50623428542/job/156206753543). The second attempt kept nine successful results, [reran interval1](https://github.com/samyakj5/erdos-272/actions/runs/50623428542/job/156477468066) and checked the combined result.
* The [17 theorem statements and axiom lists](ci-coverage/replay/PrintCoverage.txt) give only `propext`, `Classical.choice` and `Quot.sound`. The [module audit](ci-coverage/replay/AuditExtensions.txt) checked 12,837 declarations across the 1,227 extension modules. The [full import](ci-coverage/replay/imports.tsv) exposes 32,926 declarations in those same modules, including private ones. The build checked their axiom dependencies as well. The counts overlap.
* The [job record](ci-coverage/replay/jobs.json) links each result to its original run log. The [final receipt](ci-coverage/replay/receipt.json) binds the ten results to one build. See [how the replay was split](#split-kernel-check) and the [earlier single-process timeout](#what-passed-before-the-time-limit).

### Check the saved evidence

Use Python 3.11 or later at the root of a checkout containing the [saved results](ci-coverage/replay). The first command reads the files in Git. The second also checks the bytes of the one source found only in [the first Lean archive of v3.7.2](https://github.com/samyakj5/erdos-272/releases/download/v3.7.2/erdos-272-lean-01.tar.gz).

```sh
python3 -ISB examples/check_coverage_ci.py
python3 -ISB examples/check_coverage_ci.py --archive ../assets/erdos-272-lean-01.tar.gz
```

The [reader](../examples/check_coverage_ci.py) checks the saved hashes, job order, module lists and axiom reports. It reconstructs the dependencies of each replay from its targets and checks the union against the 1,860 project modules. This takes no Lean installation. For a new kernel replay see the [build instructions](#reproduce-on-a-clean-linux-machine).

## What to inspect

Write $S(n)=\binom n2+\lceil n/4\rceil$. In Lean, §3 uses $1+\lfloor(n-1)/4\rfloor$ for the ceiling on positive boards. Assume that an admissible family on the board has more than $S(n)$ members.

1. The [common-point theorem](../buildkits/Lean/endpoint-review-v2/Conjectures/Erdos272/Star.lean#L142) rules out a common point. Choose $c$ with largest minimum avoider size $h$, then another point $u$ with largest remaining minimum $k$. The [second-point lemma](../buildkits/Lean/supplement/Lean272/MiddleGoal.lean#L25) puts $u$ on the board, even if the initial abstract choice was outside it.
2. The [height bound](../extensions/LeanNext/HeightConclusion.lean#L91) supplies an avoider of size at most $1+\lfloor n/2\rfloor$ for each point. [StarExtraJoin.pairs](../extensions/LeanNext/StarExtraJoin.lean#L51) discharges the second-minimum-two case in [MiddleBridge.preliminary](../extensions/LeanNext/MiddleBridge.lean#L32). Together with [TwoPairs](../buildkits/Lean/supplement/Lean272/TwoPairs.lean#L61), this gives at most one member of size at most two and $3\le k\le h\le 1+\lfloor n/2\rfloor$. The theorem `PublicCoverage.necessary` takes no pair or height estimate as a hypothesis.
3. The [frame](../buildkits/Lean/supplement/Lean272/MiddlePartition.lean#L51) records the actual witnesses, a common interval pivot and the required orientation. `PublicCoverage.counterexample` selects the original family or its reflection with the same cardinality. When $k\ge4$ the [existence argument](../buildkits/Lean/supplement/Lean272/MiddlePartition.lean#L97) and `unique_label` give exactly one alternative for these witnesses. In particular an intermediate intersection is in the first alternative even when it cannot be split.
4. At $k=3$ the [existing theorem](../extensions/LeanNext/ADJointLowerEnd.lean#L58) rules out $n\ge82$. The surviving cases must enter the size-three rows. For $n\ge100$ the larger cases obey the [additional filters](../extensions/README.md), including the [large-minimum threshold](../extensions/LeanNext/FixedBridge15Top.lean#L63) and the [height threshold](../extensions/LeanNext/LargeHeightLabelFastComplete.lean#L86).
5. `ReleaseRanges.complement` takes the five columns of the [height proposition](../paper/tex/large.tex#L1570) and four clauses of the [large-minimum proposition](../paper/tex/large.tex#L2323). It proves in both directions that being outside their union is equivalent to falling into the five size-four rows or the three size-five/six rows in [§9](../paper/tex/coverage.tex#L4).

**Limit of the result.** In step 5, `High` and `Large` are predicates on integers. The theorem includes these cases as routes a hypothetical counterexample might take. It does not assert the family bound throughout those predicates. In particular the formal height cap in step 2 is weaker than the collection of bounds in §6. The written estimates for the cases and their connections to the numerical programs still require review. The certificate at 21 is separate.

## From the bounds to the calculations

The cap $h\le1+\lfloor n/2\rfloor$ and the five columns of §6.7 have different roles. The cap follows at once from the avoider in step 2. For example, on board 61 this gives $h\le31$. The conclusion for $k\ge5$ and $h\ge11$ on that board uses a further [counting argument](../paper/tex/large.tex#L526). Just comparing $h$ with 31 cannot give that conclusion.

For $100\le n\le299$ and $k\ge4$, the theorem `PublicCoverage.filters` gives necessary conditions in addition to the cap. By [the box and tail theorems](../extensions/LeanNext/ReducedMiddle.lean#L88) we must have $k\le15$ and $h\le36$. The lower limit on $k$ advances to $5,6,7$ at $n=188,234,262$, respectively. From 262 onward, $h\le21$. In particular, at 299 every remaining index goes to the $k\ge7$ clause. This identifies the next estimate to review. The estimate itself still needs justification.

| Paper step | Where to check its numerical inputs | Question for the mathematical review |
| --- | --- | --- |
| [Large first minimum](../paper/tex/large.tex#L1568) | [70–149](upper-70-149.md) and [150–299](upper-direct.md) | Do the two bounds combined at the common point count every relevant member with the recorded cost? |
| [Thresholds at the second minimum](../paper/tex/large.tex#L2339) | [Pairs and prices](prices.md) and the [range audit](../paper/tex/large.tex#L2673) | Are both prescribed points present in every member of size below the chosen threshold? |
| [Grouped cases through 149](../paper/tex/large.tex#L2707) | [Middle geometry](geometric.md) and [group 05](geometry-ci.md) | Do the inequalities apply on each whole group, including the combined witness alternatives? |
| [Cases from 150 onward](../paper/tex/large.tex#L2771) | [Direct comparisons](upper-direct.md), [upper geometry](upper-groups.md) and [group 09](geometry-ci.md) | Are the entries left out of the geometric index covered by the corresponding direct or separate checks? |

For example, the [range audit](../paper/tex/large.tex#L2673) has 81 choices on 42–59 and 1,890 on 60–149 for $k=7,8$ together. The threshold at 8 already covers $n=60,\ldots,65$, $k=8$, $h=8,9,10$ in all three alternatives. This removes $6\cdot3\cdot3=54$ choices and leaves 1,917. For $91\le n\le149$ the three pairs $(9,9),(9,10),(10,10)$ give another $59\cdot3\cdot3=531$ choices. These are the two totals in the public middle geometry check. The distinction between a choice and a program invocation matters because one invocation can cover several choices.

## Public build

Two [single-runner attempts](https://github.com/samyakj5/erdos-272/actions/runs/50500813495) stopped when the runner shut down. The [first split run](https://github.com/samyakj5/erdos-272/actions/runs/50524570652) lost its runner during the shared build. In the [next run](https://github.com/samyakj5/erdos-272/actions/runs/50529522831/job/155929530445) the height job stopped after 165 of 341 modules. The log shows less than 200 MiB of memory available before shutdown. GitHub also [lost contact with the price runner](https://github.com/samyakj5/erdos-272/actions/runs/50529522831/job/155929530375). No compiler verdict was recorded for that job.

The [current build](../examples/coverage_parts.py) checks the original source manifests and substitutes one proof in its temporary build tree. Compare [the original](../extensions/LeanNext/LargeHeightShortA.lean) and [the replacement](../examples/LargeHeightShortA.lean). Both prove the same statement of `LargeHeightShortA.first` for boards 100–109. The new proof uses the fast row calculation already used for boards 110–299. The [identity `LargeHeightFast.row_eq`](../extensions/LeanNext/LargeHeightFast.lean#L40) proves equality of those Boolean results for every board. Function extensionality and congruence of the scan give the original conclusion from the fast scan. Neither the statement nor the public release files change.

In a full build each stage imports only the checked results of preceding stages in the same run.

| Stage | Newly compiled modules |
| --- | ---: |
| Shared dependencies | 310 |
| Serial table checks and their joint lemma | 16 + 1 |
| Prerequisites for prices, triples and height | 31 + 183 + 311 |
| Five height jobs, five price jobs and four triple jobs | 20 + 111 + 236 |
| Consequences and window prerequisites | 10 + 4 + 15 |
| Three window jobs | 3 × 10 |
| Remaining price results and pair prerequisites | 53 |
| Further filters and five groups of pair checks | 239 + 208 |
| Remaining library | 80 |
| ReleaseRanges and CoverageInputs | 2 |
| Total | 1,860 |

Each runner compiles one module at a time. For jobs after the shared dependencies and serial checks, the [resource setup](../examples/coverage_memory.sh) allows a GitHub-hosted Linux runner to use up to 16 GiB of temporary disk space for swap during compilation. The proof commands and acceptance conditions are the same with or without this space. Each job checks the source revision, toolchain and manifests. A handoff records the hash of each input archive and each compiled file, including private declarations. The final job checks the exact list of modules and all 33 handoffs before running the axiom and kernel checks. The final report includes `parts.json`. Compare those hashes with the `Packed` lines from the 33 producers.

### Source build and final audit

[Run 50556030999](https://github.com/samyakj5/erdos-272/actions/runs/50556030999) built all 1,860 modules from source at [`bab56f8`](https://github.com/samyakj5/erdos-272/commit/bab56f8c7f0ac0e5655e692603248edf5812e459). Two hosted runners lost contact. The second attempt preserved 17 completed jobs, repeated the two interrupted jobs and finished the remaining builds. The [last job](https://github.com/samyakj5/erdos-272/actions/runs/50556030999/job/156101816527) matched all 33 input hashes, compiled `ReleaseRanges` and `CoverageInputs` and printed 17 axiom lists. Its reader stopped before the extension audit and fresh replay because Lean printed two lists over multiple lines. The corrected reader accepts whitespace inside a bracketed list and still requires all 17 theorem names, each exactly once, with only the permitted axiom dependencies.

The [producer record](ci-coverage/producers.json) links to the jobs that built the 1,858 prerequisite modules. Each entry identifies the original job, the job ID GitHub shows on the second attempt and the uploaded archive. The `parts` field gives the inner SHA-256 digests printed by the 33 jobs. For as long as GitHub retains those files the manual workflow has a `resume` option restricted to these specific archives. It checks the pinned record, run, revision, compiler, driver, dependency chain, source and object hashes, then recompiles both final modules before checking the axiom lists, declarations and kernel. No Lean source has changed since that run. Leave the option off to rebuild everything from source.

### What passed before the time limit

[Job 156103030150](https://github.com/samyakj5/erdos-272/actions/runs/50590446196/job/156103030150) at [`1c55bd3`](https://github.com/samyakj5/erdos-272/commit/1c55bd39e85774dd697b95c29e344636cb8b3079) checked the 33 input archives, recompiled the final two proofs and matched [all 1,860 module records](ci-coverage/build/modules.tsv). Lean printed [17 theorem types and axiom lists](ci-coverage/build/PrintCoverage.txt). Each listed exactly `propext`, `Classical.choice` and `Quot.sound`. The [extension audit](ci-coverage/build/AuditExtensions.txt) checked 12,837 declarations in 1,227 modules. The later `leanchecker --fresh --verbose CoverageInputs` command reached the 342-minute step limit. That job records a successful compilation and axiom audit and an incomplete single-process kernel replay.

### Split kernel check

The [split driver](../examples/coverage_kernel.py) uses the same Lean sources. All jobs verify a common SHA-256 for the compiled project files. The [Lean 4.36.0 checker](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanChecker.lean) has two replay modes. The split uses both.

* Seven jobs use `leanchecker --fresh` on import-only files. The first takes the modules independent of the 236 common-block tables and the 59 interval tables. Two jobs take the common blocks in alternate order and four take every fourth interval table. Each includes every dependency of its targets. The driver checks the actual import names and declaration counts against the source graph and the shared build. These groups overlap in their prerequisites and cover 1,551 distinct project modules.
* Three jobs cover the 307 subsequent modules in disjoint lists of 103, 102 and 102. Each invocation of `leanchecker --verbose MODULE` checks that module's declarations against its imported environment. Its imports are part of the same audited graph. Every invocation must exit successfully and name exactly the intended module. The jobs can run in parallel since their inputs are fixed by the shared build.
* The final job requires complete records from all ten jobs with the same source, run and object hashes. It verifies that [`LeanNext`](../extensions/LeanNext.lean) imports the 1,227 extension modules and has zero declarations of its own. It then checks `CoverageInputs` against its imports, `LeanNext` and `ReleaseRanges`. Thus the inventory has $1{,}551+307+1+1=1{,}860$ entries.

A split replay checks the declarations against a linked collection of environments. The [first split replay attempt](https://github.com/samyakj5/erdos-272/actions/runs/50623186246) stopped before the ten jobs because it expected identical counts from the module audit and the full import. The successful run checks each inventory separately and requires every extension module to have at least as many declarations in the full import as in the module audit. The command below attempts the separate one-process replay from an empty environment. Neither procedure checks the external computations or proves the remaining case bounds.

## Reproduce on a clean Linux machine

To reproduce the ten-job split on GitHub, the repository owner can run the [manual workflow](../.github/workflows/coverage-lean.yml) with `resume` off. This rebuilds the prerequisites. The commands below run the single-process version locally. Allow more time than the earlier 342-minute limit.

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
python3 -ISBu examples/coverage_ci.py check "$work/inputs" --jobs 1
```

The [driver](../examples/coverage_ci.py) verifies the three source manifests. It reads one module from the first [Lean source archive](https://github.com/samyakj5/erdos-272/releases/tag/v3.7.2), checking both hashes. To use a local copy, add `--archive /path/to/erdos-272-lean-01.tar.gz` to the prepare command. The check builds 1,860 modules, verifies their hashes against the build record, prints [17 statements and their axiom dependencies](../examples/PrintCoverage.lean), runs the [extension audit](../extensions/AuditExtensions.lean) and invokes `leanchecker --fresh --verbose CoverageInputs`. Require the complete run to exit successfully.

The output directory `$work/inputs/report` contains the module list, axiom lists, audit output, kernel log and receipt. The only permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.
