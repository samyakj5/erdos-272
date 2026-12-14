# Verification record

14 December 2026 · Preprint v3.7.2

The proposed result is optimality for all positive integers. The proof combines a written argument, external calculations and Lean proofs. Its correctness depends both on the computations and on the mathematical reduction to the inputs they check. We welcome independent review of both parts.

## Reproduction in progress

* A clean build of the 76 TeX files gives the [525-page manuscript](../paper/Erdos-272.pdf). The [19-page guide](../paper/guide/Erdos-272-guide.pdf) was also built from its source archive. The new [short calculation](../examples/partition.py) reproduces the parameter counts and the direct estimate for equal minima of three on 94–299. The least slack in that estimate is 14 at 97.
* The release includes the [statement comparison](bridge.md) and the exact source statement. The Lean targets for 1–20 and 300 onward are separate from the 21–299 obligations. An implication whose premises include the middle range does not prove those premises.
* The [105 additional Lean modules](../extensions/README.md) passed an axiom audit of 2,514 declarations and a fresh kernel replay. The upper bound now covers second minimum two for 176–299 and second minimum three for 160–299. In 176–299, the remaining estimates concern second minima of at least four. The full 21–299 range still requires further Lean proofs.
* The fresh [21-point replay](small.md) passed. It checked all 23,220 intersections among 216 sets. For the upper bound, the Go verifier checked 791 ordinary roots and 3,016 tail cases, with 386,629 nodes and 94,147,979 classes. Root 166 passed its separate check. This is an external certificate verification. The middle interval uses the written argument and calculations listed in the [verification guide](../REPLAY.md). A successful startup check alone does not reproduce these calculations.
* The fresh Linux replay uses the same computation sources, input files and six archives as v3.7.1. Preliminary successes include the pair and price checks, all 41 mixed cases and the calculation for 80–149 in Appendix A (2,310 alternatives, 669,882 boxes). The additional table checks in v3.7.2 also passed, including the comparison at 69 and the 152 inequalities. Other cases on the same boards require separate checks. The full numerical and endpoint replays are still in progress.
* The reviews so far have been internal and AI-assisted. The author has not personally checked the entire proof. No external acceptance or priority is claimed.

## Changes from v3.7.1

The text now distinguishes covered cells absent from the ordinary subfamily from cells absent from the whole family. In particular, a covered two-element cell contributes to the former count even if that pair is a member. The text also specifies weak left and right hits. Section 6 explains the interval of applicability of the one-sided comparison used at size seven. The new [table check](../examples/tables.py) verifies this comparison and selected printed values. The Linux instructions include the generated library path. The bibliography updates the reference for Li's outer bound.

No computational input, certificate, Lean source or program in `buildkits/` changed in this revision.
