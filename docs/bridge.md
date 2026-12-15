# What the Lean proofs establish

Write $B(n)=\binom n2+\lceil n/4\rceil$. The indexed theorem says that $B(n)$ is the greatest attainable size of a family of distinct subsets of $[n]$ in which each pair of distinct members meets in a nonempty arithmetic progression.

## Unconditional ranges

In `buildkits/Lean/endpoint-review-v2`, `erdos_272_outer_20_300` proves the indexed theorem for $1\le n\le20$ and $n\ge300$. The translation `statement_equiv` identifies the indexed statement with the corresponding value of `maxArithInterCard` for any proposed value. The translation alone gives no value on the intervening boards.

## The middle range

In `buildkits/Lean/supplement/`, the theorem `MiddlePartition.indexed` in `Lean272/MiddlePartition.lean` is **conditional** for $22\le n\le299$. For a family without a common point, let $m(x)$ be the least size of a member missing $x$. A worst point maximizes $m(x)$. The theorem has two hypotheses beyond the range.

- `Preliminary` requires that a counterexample with a worst point has at most one two-element member and largest avoidance minimum $h\le1+\lfloor n/2\rfloor$.
- `checks` requires the applicable family bounds in `Tests`, `MainTests` and `LocalTests` for every family with the specified witnesses and orientation.

Lean selects the two points with largest avoidance minima $h\ge k$, derives $k\ge3$ from the pair restriction, and reflects the witnesses and common hull pivot together when needed. It proves that the cases cover the family and supplies incidence bounds in the second and third alternatives for $k\ge4$. For example, it assigns $(n,k,h,j)=(61,6,10,1)$ to the separate bound `tenSix`. That bound remains an input to the theorem.

All 49 supplementary modules compiled and imported together. The axiom audit passed for 1,677 declarations across those modules and the two supporting modules. A fresh Lean kernel replay of `Lean272` and its imports succeeded. These checks leave the displayed hypotheses intact. The manuscript uses a separate clique certificate at $n=21$ and external finite comparisons on $22\le n\le299$. A fresh kernel replay of the supplement does not check those calculations.

## Further reductions

The [additional Lean results](../extensions/README.md) include [`StarExtraJoin.pairs`](../extensions/LeanNext/StarExtraJoin.lean) for 22–299 and [`ADJointLowerEnd.triples`](../extensions/LeanNext/ADJointLowerEnd.lean) for 82–299. For 100–299, [`ReducedMiddle.indexed`](../extensions/LeanNext/ReducedMiddle.lean) concludes the stated maximum from `ReducedMiddle.Tests`. Its remaining tests concern second minima from four to fifteen. For 262–299 the range narrows to seven through fifteen with first minimum at most 21. Those tests still require proofs. The full indexed equality on 21–299 remains open in Lean.
