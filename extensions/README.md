# Further Lean results for the middle range

These files extend the [supplement](../docs/lean.md#optional-supplement). The equality for every positive integer still requires additional Lean proofs for 21–299. Use the [statement comparison](../docs/bridge.md) for the connection to the original problem.

## What the library proves

The names below omit `Conjectures.Erdos272.Middle.`. Write
$S(n)=\binom n2+\lceil n/4\rceil$. For a point $c$ on the board, let $m(c)$ be the minimum size of a family member missing $c$. For a family with no common point, let $h$ and $k$ denote the largest and second largest of these minima, taken at distinct points. Ties are allowed. The two witnesses in Lean are `Witness` and `Second`. An ordered frame has $k\le h$. In that reduction, any family exceeding
$S(n)$ must have $h\le 1+\lfloor n/2\rfloor$ by
[`HeightConclusion.height`](LeanNext/HeightConclusion.lean).

### Cases requiring no additional tests

Unless specified otherwise, each range extends through $n=299$.

* **$k=1,2$.** For $22\le n\le299$, the on-board choice in
  [`MiddleBridge.preliminary`](LeanNext/MiddleBridge.lean) already has
  $k\ge2$ by `MiddleGoal.second_on_board`.
  [`StarExtraJoin.pairs`](LeanNext/StarExtraJoin.lean) supplies the entire
  `PairCase` at $k=2$, with the second point on the board and the height cap.
* **$k=3$.** [`ADJointLowerEnd.bound` and `.triples`](LeanNext/ADJointLowerEnd.lean)
  cover every height from $n=82$. Earlier coverage includes $h=3$ from
  $n=52$ by [`TripleFinish.equal_three`](LeanNext/TripleFinish.lean) and
  $h\le5$ at $n=80,81$ by [`ADJointApply.small`](LeanNext/ADJointApply.lean).

For **$k=4,5,6$**, each entry is a sufficient lower bound on $n$ for
$|F|\le S(n)$. The first column of bounds lists consecutive heights
$h=k,k+1,\ldots,15$ in order.

| $k$ | $k\le h\le15$ | $16\le h\le1+\lfloor n/2\rfloor$ (uniform) | All admissible heights |
|---|---|---:|---:|
| 4 | 150, 164, 158, 158, 158, 164, 162, 160, 162, 162, 162, 164 | 165 | 165 |
| 5 | 218, 202, 194, 184, 194, 206, 203, 202, 202, 202, 202 | 206 | 218 |
| 6 | 224, 230, 227, 228, 230, 236, 242, 243, 248, 254 | 262 | 262 |

These are consequences of the start functions in
[`SmallBridgePenalty.bridge`](LeanNext/SmallBridgePenaltyTest.lean) and
[`SmallBridgeDense.bridge`](LeanNext/SmallBridgeDenseTest.lean), combined
with [`LargeHeightPlaneTable.uniform`](LeanNext/LargeHeightPlaneTable.lean).
The same file's `bridge` gives finer tall-height cutoffs.

For $100\le n\le299$, [`FixedBridge15Top.bound`](LeanNext/FixedBridge15Top.lean)
also excludes $k$ at or above 12, 13, 14, 15 and 16 on the respective
intervals 100–112, 113–123, 124–146, 147–268 and 269–299.
[`LargeHeightLabelFastComplete.uniform`](LeanNext/LargeHeightLabelFastComplete.lean)
excludes $h$ at or above 37, 36, 33, 31, 28 and 22 for
$k=4,5,6,7,8$ and $k\ge9$, respectively, under the height cap.

### What remains conditional

[`MiddleBridge.indexed`](LeanNext/MiddleBridge.lean) gives the exact indexed
maximum on $22\le n\le299$ given `PairCase`, `Triples` and `Larger`.
After the results above, residual triple cases below 82 and the surviving
$k\ge4$ cases still require proofs.

For $100\le n\le299$, [`ReducedMiddle.indexed`](LeanNext/ReducedMiddle.lean)
requires `ReducedMiddle.Tests n`. This asks for `MainTests` on the filtered
frames with [`HundredWindow.SizeFloor`](LeanNext/HundredWindow.lean), the
extra $k=8$ height condition, and each applicable alternative
$j\in\{1,2,3\}$ with its incidence bounds. The filter uses the earlier
all-height cutoffs 188, 234 and 262 for $k=4,5,6$.
Its `box` gives $4\le k\le15$ and $k\le h\le36$.
For $n\ge262$, `tail` gives $k\ge7$ and $h\le21$ ($h\le20$ through 274).
At $294\le n\le299$,
[`SevenBridge.seven`](LeanNext/SevenBridgeSeven.lean) excludes $k=7,h\le15$
and [`SevenBridge.eight_low`](LeanNext/SevenBridgeFee.lean) excludes $k=8,h\le9$.

[`AuditExtensions.lean`](AuditExtensions.lean) checks axiom dependencies
across the 1,227 modules imported by [`LeanNext.lean`](LeanNext.lean).
The module count measures source coverage. The remaining test hypotheses
prevent an unconditional conclusion for the full middle range. The external certificate at 21 still needs a Lean proof.

## Replay

Use the Linux environment in [Checking the Lean proofs](../docs/lean.md). Complete the endpoint and optional supplement steps, then continue in the same writable copy of `buildkits/Lean/endpoint-review-v2`. The extension is in the repository on `main`, outside the v3.7.2 archives.

```sh
set -eu
test -d Lean272
test ! -e LeanNext
test ! -e LeanNext.lean
test ! -e AuditExtensions.lean
cp -R ../../../extensions/LeanNext .
cp ../../../extensions/LeanNext.lean ../../../extensions/AuditExtensions.lean .
sha256sum --strict --quiet -c ../../../extensions/SHA256SUMS
printf '\n[[lean_lib]]\nname = "LeanNext"\n' >> lakefile.toml
export LEAN_NUM_THREADS=1
lake build LeanNext
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true AuditExtensions.lean
lake env leanchecker --fresh --verbose LeanNext
```

On 14 December 2026, the [axiom audit](AuditExtensions.lean) checked 12837 declarations in 1227 modules. The only allowed dependencies on axioms were `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay of `LeanNext` and its imports passed. Require exit status zero throughout and the following audit line.

```text
Extensions passed. Checked 12837 declarations in 1227 modules.
```

The [source hashes](SHA256SUMS) correspond to the files used in that replay. The SHA-256 of the manifest itself is `d97e9b3c38c0858d299e6f8fb85ec265bff0d0bb6d10c736520dde710e7b6d27`.
