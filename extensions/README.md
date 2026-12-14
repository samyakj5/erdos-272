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

For $176\le n\le299$, [`StarUniform.pairCase`](LeanNext/StarUniform.lean) proves the full $k=2$ estimate, with the height cap supplied by `HeightConclusion.height`. In the star case the proof first handles small $h$ and then bounds the costs of progressions through the centre. A finite price table inside Lean covers each remaining $n$. The reflection argument gives both orientations. [`StarUniform.preliminary`](LeanNext/StarUniform.lean) puts these estimates together.

For $22\le n\le175$, [`StarSix.indexed`](LeanNext/StarSix.lean) isolates the arithmetic still needed for stars in its `Residual` hypothesis. [`StarNegative`](LeanNext/StarNegative.lean) and [`StarWidths`](LeanNext/StarWidths.lean) develop the bounds for the two signs. The file [`StarInterval`](LeanNext/StarInterval.lean) proves the primitive-pair estimates for intervals.

For $k=3$, [`ADFinal.triples`](LeanNext/ADFinal.lean) proves the complete estimate for $160\le n\le299$. The argument combines two counts of the rows with a fixed extremal point. It also handles ties between the largest two minima.

For the next two values of $k$, [`ReuseOuter.four` and `ReuseOuter.five`](LeanNext/ReuseOuter.lean) recover the upper bound in the following ranges.

* $k=4$, $182\le n\le299$, and $h\le\lfloor n/10\rfloor-14$.
* $k=5$, $250\le n\le299$, and $h\le\lfloor n/10\rfloor-20$.

### What remains in Lean

For $176\le n\le299$, [`UpperOnly.indexed`](LeanNext/UpperOnly.lean) reduces the full maximum to a single hypothesis named `AssignedTests`. This hypothesis still requires the assigned estimates for $k\ge4$. The theorem supplies the pair and triple estimates itself. Its conclusion uses an injective family indexed by $\operatorname{Fin}(t)$ and a nonempty arithmetic progression for each pair of distinct indices.

For the rest of 22–175, [`MiddleBridge.indexed`](LeanNext/MiddleBridge.lean) lists the three estimates to supply for each board. In 160–175 the triple estimate is available. The certificate at 21 still needs a Lean proof.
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

On 14 December 2026, the [axiom audit](AuditExtensions.lean) checked 2514 declarations in 105 modules. The only allowed dependencies on axioms were `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay of `LeanNext` and its imports passed. Require exit status zero throughout and the following audit line.

```text
Extensions passed. Checked 2514 declarations in 105 modules.
```

The [source hashes](SHA256SUMS) correspond to the files used in that replay. The SHA-256 of the manifest itself is `3d02c9d62accf3e7048e0c3eab48a3707d92936cc18459241cc21321f7193ea7`.
