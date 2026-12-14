# Verification record

14 December 2026 · Preprint v3.7.2

The proposed result is optimality for all positive integers. The proof combines a written argument, external calculations and Lean proofs. Its correctness depends both on the computations and on the mathematical reduction to the inputs they check. We welcome independent review of both parts.

## Reproduction in progress

* A clean build of the 76 TeX files gives the [525-page manuscript](../paper/Erdos-272.pdf). This checks the typesetting only.
* The release includes the [statement comparison](bridge.md) and the exact source statement. The Lean targets for 1–20 and 300 onward are separate from the 21–299 obligations. An implication whose premises include the middle range does not prove those premises.
* The proof at 21 uses independent certificate checks. The middle interval uses the written argument and calculations listed in the [verification guide](../REPLAY.md). A successful startup check alone does not reproduce these calculations.
* The fresh Linux replay uses the same computation sources, input files and six archives as v3.7.1. Preliminary successes include the pair and price checks, all 41 mixed cases and the calculation for 80–149 in Appendix A (2,310 alternatives, 669,882 boxes). Other cases on the same boards require separate checks. The full numerical and endpoint replays are still in progress.
* The reviews so far have been internal and AI-assisted. The author has not personally checked the entire proof. No external acceptance or priority is claimed.

## Changes from v3.7.1

The text now distinguishes covered cells absent from the ordinary subfamily from cells absent from the whole family. In particular, a covered two-element cell contributes to the former count even if that pair is a member. The text also specifies weak left and right hits. Section 6 explains the interval of applicability of the one-sided comparison used at size seven. The new [table check](../examples/tables.py) verifies this comparison and selected printed values. The Linux instructions include the generated library path. The bibliography updates the reference for Li's outer bound.

No computational input, certificate, Lean source or program in `buildkits/` changed in this revision.
