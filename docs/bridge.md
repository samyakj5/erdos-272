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

The [additional Lean results](../extensions/README.md) include [`ADFinal.triples`](../extensions/LeanNext/ADFinal.lean) for 160–299 and [`StarUniform.pairCase`](../extensions/LeanNext/StarUniform.lean) for 176–299. On 176–299, [`UpperOnly.indexed`](../extensions/LeanNext/UpperOnly.lean) gives the indexed maximum conditional on the assigned estimates for second minimum at least four. In the smaller range 22–175, [`MiddleBridge.indexed`](../extensions/LeanNext/MiddleBridge.lean) describes the remaining proof obligations.
