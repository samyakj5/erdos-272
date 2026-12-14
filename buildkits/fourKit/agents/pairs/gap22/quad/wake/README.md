# Grouped records for two four-members with a two-point overlap

This is the minimum-size-four case of [the overlap note](../ascent/README.md). Use the [coarse parameters and staircase](../floor/README.md) for $4<h$ and the [grouped candidate algorithm](../cruise/README.md). The case assessed here has no members shorter than four. Two members $Y,Z$ of size four meeting in precisely two positions are assumed present. Both contain $c$, the vertex attaining $h$. Write
$$Y=\{c,x,y,z\},\qquad Z=\{c,x,a,b\}.$$
There is also a four-member missing $x$, since every position other than $c$ has an avoiding member of size at most four. It contains $c$. Thus avoiders through $x$ have the three-partner bound degree. The other avoiders have the two-by-two grid bound in the overlap note, using first hits in the two petals $\{y,z\}$ and $\{a,b\}$. For the initial deficit allowance one can consequently take $U\le 7(n-h+1)$ by the fixed-pair theorem, together with the same allowance on $R$ as in the grouped candidate algorithm.

As in [the mandatory-hit refinement](../pulse/README.md), for each prospective right term $v\ge p$, check the guaranteed ordinary cells that no possible covering member can extend to $v$. If this class is nonempty, let $k$ be its largest guaranteed right endpoint. A candidate with nearest terms $u\le p\le v$ must have a possible ordinary cell containing $[u,k]$. Thus require $u$ at least the smallest start of such a possible cell. If none exists one can take this requirement to be $p$. In this situation there is already no valid family at this panel node. The resulting requirement is nondecreasing in $v$. Failed tests in the grouped filtering are represented by a miss count of $n^2$, preserving the monotonicity used to compute the mask of acceptable extra terms. In that computation, $u=-1$ or $v=n$ means the core has no term on the corresponding side before the addition. Full proposed four-members are checked directly.

The refined routine tests the nearest terms of the size-$h$ member missing $c$ and calculates bounds $r$ on $R$ and $t$ on $R-D$ as in the overlap note. The routine registerPairs obtains the bound $2R\le M+D$ from that note. Here there are no fixed nonordinary steps. The two estimates for each anchor pair come from the same grouped candidate algorithm and marked reserves as before.

In box, list all viable four-members through $c$. For each possible choice of $x,Y$, bound the grid by the two largest column scores from the overlap note, after excluding $x$. The four-member labels are ordered so the two residual labels are in increasing order. For each pair of residual labels $y<z$, take the largest three entries in the list
$$f(y,w)+f(z,w)\qquad(w\notin\{c,y,z\}).$$
Add the largest two and decrease the sum by the positive part of the entry at $x$ minus the third largest. This gives the maximum sum after deleting $x$, including ties. Divide by four and round down, then add degree at $x$. Take the maximum over choices, before and after charging the debt of $Y$, to get the raw and adjusted bounds $u,v$ of the overlap note. The code may omit the nonordinary debt term when the budget is large.

All deficit tests and updated upper bounds are precisely those in the overlap note. If further examination is needed and the raw remaining allowance is below 60, examine both $Y,Z$ among the actual candidate list. Require disjoint petals. Use the least of the four order prices for the grid. Charge the larger of the ordinary losses for the two proposals, and independently the larger of the nonordinary losses, since these concern different parts of the deficit. If no pair of witnesses survives, the node clears. Otherwise retain the raw bound on $D+1$ for the next round. Keeping the raw bound without any examination of $Z$ is also valid.

The grouped candidate capacities apply as stated in the cited note, with at most $\binom{50}2+68=1293$ occurrences of any one label among the listed four-members for $n\le52$. The remaining recursion uses [coverage inference](../drift/README.md).

## Replay

Use stairs.cpp with SHA1 b11aea46217dd7d39d811a2a018658f2f9826c57. The build and argument syntax are as in [the grouped candidate algorithm](../cruise/README.md). The local full-board runs are recorded in whole.log. Only final CLEAR or the individual pivots outside a complete list of OPEN results are used. All OPEN pivots require their own certificates.

    bash build.sh
    python3 -IBu check.py 34:5 40:9 30:5
