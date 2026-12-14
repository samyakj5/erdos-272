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

In particular, `HeightConclusion.height` proves $h\le 1+\lfloor n/2\rfloor$ in any counterexample with the stated witnesses. This supplies the height part of `MiddlePartition.Preliminary`. Its restriction on two-element members still requires a separate argument. The bounds for $k=3$ cover the stated configurations on those boards. Other configurations on the same boards remain.

[`PairFlags`](LeanNext/PairFlags.lean) reduces a case involving two-element members to additional estimates and numerical tests. [`GridSpecial`](LeanNext/GridSpecial.lean) concerns a subcase of root 166 on the 21-point board. The full 21-point certificate still uses the [external checker](../docs/small.md).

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

On 14 December 2026, the [axiom audit](AuditExtensions.lean) checked 822 declarations in 34 modules. The only allowed dependencies on axioms were `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay of `LeanNext` and its imports passed. Require exit status zero throughout and the following audit line.

```text
Extensions passed. Checked 822 declarations in 34 modules.
```

The [source hashes](SHA256SUMS) correspond to the files used in that replay. The SHA-256 of the manifest itself is `c200a6cca92ad76356b3e3b6b40b6a4ae7e07d48ec327dd739815076fea60b15`.
