# Verification record

21 December 2026 (UTC) · Preprint v3.7.2

The proposed result is optimality for all positive integers. The proof combines a written argument, external calculations and Lean proofs. Its correctness depends both on the computations and on the mathematical reduction to the inputs they check. We welcome independent review of both parts.

## Results and scope

All 19 groups of the internal Linux replay passed. All five [public numerical audits](numerical-ci.md#saved-audit-results) then passed on GitHub. The last audit finished at 2026-12-19 22:34:09 UTC. These runs comprise 111 input jobs and five final checks. They cover groups 02, 03, 05, 06, 09–14 and 16 of the original replay. The [public endpoint build](endpoint-ci.md) and the [Lean work on the preliminary bounds](inputs-ci.md) have separate records.

All ten jobs in the [split Lean replay](inputs-ci.md#public-result) and the [final check](https://github.com/samyakj5/erdos-272/actions/runs/50623428542/job/156496654549) passed. The 1,860 project modules include the common-point theorem, the preliminary pair and height bounds, and the case selection theorem on 22–299. See the [saved results and reader](inputs-ci.md#check-the-saved-evidence) and [remaining mathematical questions](inputs-ci.md#from-the-bounds-to-the-calculations).

The [saved archives and comparison commands](numerical-ci.md#quick-comparison-with-the-release) allow a reader to check the numerical outputs against the release. The proof also needs the counting arguments that translate possible families into those comparisons. In particular a successful calculation alone does not prove the height and large-minimum estimates in §6.

The [recorded group logs](logs/README.md) and [case assignment](coverage.md) accompany the numerical results. The [axiom report](axioms.md) records a separate inspection of an earlier build of the endpoint theorems and the linear-error variant.

* The [two separate endpoint replays](range-replays.md) passed using earlier builds with matching source digests. The [public checks](endpoint-ci.md) track the clean build and the theorem statements. The combined statement and its imports also passed the fresh kernel replay described below.
* A clean build of the 76 TeX files gives the [525-page manuscript](../paper/Erdos-272.pdf). The [19-page guide](../paper/guide/Erdos-272-guide.pdf) was also built from its source archive. The new [short calculation](../examples/partition.py) reproduces the parameter counts and the direct estimate for equal minima of three on 94–299. The least slack in that estimate is 14 at 97.
* The release includes the [statement comparison](bridge.md) and the exact source statement. The Lean targets for 1–20 and 300 onward are separate from the 21–299 obligations. An implication whose premises include the middle range does not prove those premises.
* The [1,227 additional Lean modules](../extensions/README.md) passed an axiom audit of 12,837 declarations and a fresh kernel replay. They prove the bound for second minimum two on 22–299 and second minimum three on 82–299. The all-height bounds for second minima four, five and six start at 165, 218 and 262 respectively. The full Lean proof for 21–299 is still in progress.
* The [four-point comparison](four.md) passed 2,448 runs and 222,876 boxes. The audit checked 1,380 price vectors and 171,344 additional inequalities. The [separate diagnostic](spark.md) matched all 7,295 placements and their node counts, totaling 10,021,208 nodes. Neither safety guard fired.
* The fresh [21-point replay](small.md) passed. It checked all 23,220 intersections among 216 sets. For the upper bound, the Go verifier checked 791 ordinary roots and 3,016 tail cases, with 386,629 nodes and 94,147,979 classes. Root 166 passed its separate check. This is an external certificate verification. The middle interval uses the written argument and calculations listed in the [verification guide](../REPLAY.md). A successful startup check alone does not reproduce these calculations.
* All numerical groups in the internal Linux replay passed. The [replay record](replay-numerical.json) includes all 660 Appendix B comparisons, 710 upper pivots at size six and the two size-five lists of 1,106 and 935 inputs. The optional Lean supplements also passed. The [endpoint record](endpoint-internal.json) gives the two attempts at group 19. The first hit its 48-hour limit. The second reused the compiled files, ran a fresh Lean kernel check of `OuterBridge` and its imports, and exited successfully at 23:46:56 UTC on 17 December. It checked 16 declarations for axiom dependencies.
* The [external review](https://erdosproblemaday.com/submission/nqtzk4) is partial. The author has not personally checked the entire proof. The computer checks leave the application of the mathematical bounds to be reviewed.

## What was replayed

The run began with the v3.7.1 source inventory. We compared it with the [v3.7.2 inventory](https://github.com/samyakj5/erdos-272/blob/v3.7.2/FILES.json). All 20,477 entries under `buildkits/` agree, as do the sizes and SHA-256 digests of all six data archives. The new [printed-table check](../examples/tables.py) ran separately against v3.7.2. It passed the calculation at 69 and all 152 inequalities. The replay record lists each completed group, selected output and transcript digests.

The [four-point audit](four.md) covered all 9,814 jobs. It included the separate guarded calculation for 04180 from this run and all 15 leaves of the subdivision of 03229. The [upper-board calculations](upper-groups.md) and [21-point certificate](small.md) have their own checks. These results concern the stated inputs. The written reduction of arbitrary families to those inputs still warrants independent review.

For the endpoint build we prepared the pinned Mathlib dependencies, including `Mathlib.Data.ENat.Lattice` and `Mathlib.Analysis.Asymptotics.Defs` for the bridge. Those two external imports were added to the dependency cache from source during the build, before bridge verification. We kept the release sources, verifier and existing objects unchanged.

## Changes from v3.7.1

The text now distinguishes covered cells absent from the ordinary subfamily from cells absent from the whole family. In particular, a covered two-element cell contributes to the former count even if that pair is a member. The text also specifies weak left and right hits. Section 6 explains the interval of applicability of the one-sided comparison used at size seven. The new [table check](../examples/tables.py) verifies this comparison and selected printed values. The Linux instructions include the generated library path. The bibliography updates the reference for Li's outer bound.

No computational input, certificate, Lean source or program in `buildkits/` changed in this revision.
