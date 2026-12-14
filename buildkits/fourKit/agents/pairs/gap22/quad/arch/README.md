# Two four-members meeting in three positions

Let the board, family, $h$, and $c$ be as in the [two-overlap calculation](../wake/README.md), with $h>4$ and no member smaller than four. Suppose no two four-members meet in exactly two positions, but some two meet in three. In particular all four-members contain $c$. The witness of size at most four missing any $x\ne c$ has size exactly four.

## A disjoint third petal

Take two four-members $Y=\{c,x,y,a\}$ and $Z=\{c,x,y,b\}$ with $x<y$. Their common triple is a progression. There is a four-member $T$ meeting each in $c$ alone. To see this, suppose the contrary. Any four-member distinct from both then has to use a label in $\{x,y,a,b\}$. If it uses just $a$ or $b$ and no common label, it meets one of the original members in exactly two positions. Hence it must use $x$ or $y$. If it uses only one of those two, it needs both $a$ and $b$ to avoid intersections of size two. In particular witnesses missing $x$ and missing $y$ must be $\{c,y,a,b\}$ and $\{c,x,a,b\}$. Consequently every pair of the four labels $x,y,a,b$ forms a progression together with $c$. Some two labels on the same side of $c$ must be at distances $t,2t$ on that side. No point on the opposite side can form a progression with $c$ and each of these two, and no third distance on their own side is in ratio two with both. This proves the claim.

## Counting the avoiders

Use the [fixed-pair prices](../floor/README.md) $V_j$ on the board with $c$ omitted and $j$ further exclusions. Every crooked avoider either hits $\{x,y\}$ or, by its hits of $Y,Z$, contains $a,b$ and misses both $x,y$. The second class costs $V_2(a,b)$. The first costs at most the smaller of degree at $x$ plus height at $y$ and vice versa. Use $T$ as the three-partner witness for both $x$ and $y$. Neither previously omitted label can be a partner. When using the maximum over viable witnesses in repair, this $T$ is always available.

Also split the first class by first hits in $\{x,y\}$ and $T\setminus\{c\}$. The two lists are disjoint. For each pair of labels the average price in this grid is $(V_0+2V_1+2V_2+V_3)/6$. The routine score1 also minimizes over all twelve orders. For preliminary bounds it suffices to maximize over pairs $x,y$ forming a progression with $c$, and all $a,b$ for the extra $V_2$ term. Even the coarse seven-pair allowance of the two-overlap calculation suffices.

The list in box contains viable four-members as in the [grouped algorithm](../cruise/README.md). For each pair $x,y$ retain each possible outer label and the corresponding index. There are at most $3(n-1)$ pairs $x,y$ to consider, since for each $x$ the other label is one of the three third terms of a progression through $c,x$. For these two witnesses maximize the degree-plus-height and $V_2$ price with and without charging the largest obligatory ordinary omission and largest obligatory nonordinary omission separately. This gives the same raw and adjusted inequalities as in [the two-overlap note](../ascent/README.md). The closer pass also maximizes both omissions over $T$ and uses the grid score. It clears only when every admissible choice fails.

## Replay

Use the same board commands as for [the two-overlap calculation](../wake/README.md). The source arch has SHA1 2103d0a2c64d0e6193c52b913c31535243470e4b and uses the [step splits](../spark/README.md) through 40. The source arch52 (aa710e17783bb0f9fe7368b551d2cdf80bffab2a) uses the ordinary panel alone through 52. The [exterior version](../coast/README.md) in vault solves the remaining pivot 25:5:0:12.
