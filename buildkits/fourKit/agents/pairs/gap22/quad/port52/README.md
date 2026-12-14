# Four-members disjoint away from the root

Use the family, $h$, $c$, $p$ and target $B$ in the [rooted calculation](../floor/README.md). The largest avoiding minimum is $h>4$, the second largest four. Here every member has size at least four and every two four-members meet in exactly one position. In particular they meet in $c$. These are precisely the hypotheses of the disjoint case of [Rods](../../../../algebra/rods.md).

## Four-members

A four-member exists by the second largest minimum, and every $x\ne c$ has a four-member missing it. Thus there are at least two. After removing $c$ these four-members give pairwise disjoint triples, each hit by every avoiding member, in particular by one of size $h$. Thus their total number $t$ satisfies
$$2\le t\le t_0=\min(h,\lfloor(n-1)/3\rfloor).$$
Count these $t$ members, both progressions and crooked ones, separately. Apply the [grouped calculation](../cruise/README.md) and [registered-pair inequality](../ascent/README.md) to the members of size at least five. In the through class $R$ the threshold is five. The minimum-size ordered first-hit estimate is now $h(n-4)-\binom h2+1$ through $n=36$ and one unit larger thereafter. The one-unspanned-pair shapes of size four are dropped. Only progression members of size at least five are used in the panel or in the nonordinary capacities. The avoiding crooked class $U$ retains size threshold $h$. The goal variable in the code is $B-N-t_0$, where $N$ is the initial nonordinary allowance.

## Prices

For any two distinct four-members put $Y,Z$ equal to their two three-term sets after deleting $c$. Every avoiding member has a first hit in each triple according to any two orders. If these hits are $x\in Y,y\in Z$ with respective zero-based ranks $i,j$, there are $i+j$ earlier positions in addition to $c$ that cannot occur in this class. Its price is $V_{i+j}(x,y)$ from the grouped calculation. A coarse allowance on $U$ is therefore $9(n-h+1)$.

If one sums only over a row with fixed $x$ at rank $i$, the three cells together cost at most degree at $x$ for $i=0$ and height at $x$ otherwise, using $Z$ as partners in both estimates. These quantities include the free-pair bound at $x$. One may use the same rule in the columns. Thus for each pair of orders the sum over the rows of the smaller of the row price and the sum of cell prices bounds $U$, as does the analogous column sum. Minimize over orders in gridValue.

For quicker bounds average the basic cell prices over all 36 choices of orders. With arguments omitted let
$$f=V_0+2V_1+3V_2+2V_3+V_4.$$
The total contribution of a cell to this average is $f/9$. In the row at $x$, bound the numerator by the sum of its three largest entries $f(x,y)$ on all other nonroot labels. Further bound this numerator by $3(\mathrm{degree}(x)+2\,\mathrm{height}(x))$, by applying the row bound before averaging. Both bounds apply to the average of the smaller charges, so their minimum is also valid. The initial estimate uses the three largest such row bounds, divided by nine with rounding down.

## Choosing witnesses

Use [the list of four-members](../wake/README.md) tested by the current ordinary staircase and the current deficit allowance. The number $t$ is also bounded by one third of the total number of different labels outside $c$ in that list, rounding down. Charge the improvement over $t_0$ as the correction in box.

For each viable triple $Y$ use its three row bounds, both directly and less its mandatory progression deficit. This gives the two maxima in [the combined budget test](../ascent/README.md). If the remaining raw allowance is less than 68, test the actual candidate pairs $Y,Z$ in more detail. In the mandatory deficit use the larger of the ordinary losses and separately the larger of the nonordinary losses. Each individual upper bound using $Y$ alone and each using $Z$ alone must be high enough after these losses. Then require that the best grid price is high enough too. If all candidates fail, the node clears. A successful comparison for a candidate simply leaves the raw bound in force and the panel may split. All raw bounds are only needed under the assumption of a counterexample, so filtering by previously proved necessary conditions and then using the surviving maxima remains valid.

## Replay

Use stairs.cpp with SHA1 3947474e1b8d3287f9be57d1641000e8755e2800 in this directory. The step split is absent in this version. A parameter pair requires CLEAR, or further separate proofs of all unresolved pivots.

    bash build.sh
    python3 -IBu check.py 41:5

See the [unified ledger](../largeledger.py) for the full parameters, splits and further checks.
