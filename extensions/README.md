# Further Lean results for the middle range

These files extend the [supplement](../docs/lean.md#optional-supplement). The equality for every positive integer still requires additional Lean proofs for 21–299. Use the [statement comparison](../docs/bridge.md) for the connection to the original problem.

## What the library proves

Write $B(n)=\binom{n}{2}+\lceil n/4\rceil$. For a family $\mathcal F$ with no common point, let $m(c)$ be the minimum size of a member missing the point $c$. Let $h$ and $k$ be the largest and second largest values of $m(c)$, taken at distinct points. Ties are allowed. The files use the namespace `Conjectures.Erdos272.Middle`.

| Lean theorem | Scope of the upper bound $\lvert\mathcal F\rvert\le B(n)$ |
| --- | --- |
| [`HeightConclusion.bound`](LeanNext/HeightConclusion.lean) | Some board point $c$ has the property that every member missing it has at least $m$ elements, where $2m\ge n+3$. No size restriction on the board is needed. |
| [`TripleEnd.equal_three`](LeanNext/TripleEnd.lean) | $h=k=3$ and $94\le n\le299$. |
| [`UnequalEnd.unequal_three`](LeanNext/UnequalEnd.lean) | $k=3$, $4\le h\le 4+\lfloor(n-92)/12\rfloor$ and $92\le n\le299$. |
| [`UnsplitRank.bound`](LeanNext/UnsplitRank.lean) | $k\ge5$, $n<3k$, every member has at least $k$ elements and the level of size $k$ satisfies `RankOverlap.Unsplit`. |

In the last row, take any two distinct members of size $k$ whose intersection $I$ has between $2$ and $k-2$ elements. The hypothesis says that no member of size $k$ meets $I$ in a nonempty proper subset.

In particular, `HeightConclusion.height` proves $h\le 1+\lfloor n/2\rfloor$ in any counterexample with these witnesses.

### Pairs and further triple cases

Any two two-element sets in the family intersect. If the family contains two or more such sets, they either share a centre or include the three edges of a triangle. In the triangle case every member contains at least two of the three vertices. [`TriangleBridge.bound`](LeanNext/TriangleBridge.lean), applied with [`PairBridge.triangle_test`](LeanNext/PairBridge.lean), proves the upper bound for this case at every $n\ge22$. Up to 51 the proof subtracts a correction determined by the presence or absence of a long interval. The correction uses the checked inequalities in [`TriangleCheck`](LeanNext/TriangleCheck.lean). From 52 onwards the progression count suffices.

For $22\le n\le299$, [`PairBridge.pairCase`](LeanNext/PairBridge.lean) reduces $k=2$ to a numerical condition on stars. This condition, `StarChecks`, is still a hypothesis. For $k=3$, [`UnequalGap.large_graph`](LeanNext/UnequalGap.lean) applies for $220\le n\le299$ and $5h\ge2n$ when the number of rows counted by `avoidRows` exceeds `UnequalHigh.lowBound n`. [`UnequalOpenings.Frame.broad`](LeanNext/UnequalOpenings.lean) covers the same range under the stated frame hypotheses and $25(p+b+h)\ge34n$.

### What remains in Lean

[`PairBridge.indexed`](LeanNext/PairBridge.lean) states the indexed maximum for a fixed board in 22–299 given three inputs. These are the remaining arithmetic test for stars, [`MiddleBridge.Triples`](LeanNext/MiddleBridge.lean) for the remaining triple cases and [`MiddleBridge.Larger`](LeanNext/MiddleBridge.lean) for $k\ge4$. Verifying a case on a board does not by itself prove the maximum on that board. [`GridSpecial`](LeanNext/GridSpecial.lean) handles one subcase of root 166 on the 21-point board. The complete 21-point certificate still uses the [external checker](../docs/small.md).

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

On 14 December 2026, the [axiom audit](AuditExtensions.lean) checked 1296 declarations in 52 modules. The only allowed dependencies on axioms were `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay of `LeanNext` and its imports passed. Require exit status zero throughout and the following audit line.

```text
Extensions passed. Checked 1296 declarations in 52 modules.
```

The [source hashes](SHA256SUMS) correspond to the files used in that replay. The SHA-256 of the manifest itself is `bbd7243746a607ca981fa2f804acec480b5d36aff3c870ee2683f3178eaa0fda`.
