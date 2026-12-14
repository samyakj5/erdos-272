# Supplementary projection checks and ordinary length convention

This supplements [pier225.md](pier225.md). The previous price in [try224.py](try224.py) combines two estimates. The direct estimate covers all crooked rows with no credits for missing regulars. The projection estimate adds the price of the rows with crooked projection and of those with progression projection. Credits in the latter use the very same candidate ceiling as the progression-projection bound.

## Variants of the direct estimate

In [try227.py](try227.py) take also the unprotected value of [weight144a.py](weight144a.py). The latter is its second output. With notation q=Q−1−max(r,s), D=z−(A−Q)(T−Q), use

    floor((w + 2(HD−cut))/(2q)) + half.

Here w uses doubled units, cut is the already proved correction for used strip edges and the remaining exterior label count is half from balcony215. These terms spend no missing regulars. The existing cloud45 estimate is retained independently. In [wind228.py](wind228.py) the unprotected direct price is restricted to the prescribed positive central masks, using the weight145 menu and the slope and nearest-point estimates. No protected regular is assumed for this price. The old unmarked choices are still available as upper bounds.

In [try232.py](try232.py) a final alternative tests an unresolved mode with the full regular and direct accounting of wing214. Apply [labels215.md](labels215.md) and [chart203.md](chart203.md) to this alternative independently. Each solution of a mode uses one complete upper bound. The two uses of a regular loss never add. [patch234.py](patch234.py) tries the earlier chart205 subdivision as a first test. A successful alternative suffices for that chart. Variants [try238.py](try238.py) and [try239.py](try239.py) use the ordinary length convention specified below.

## Corners

[beam230.cpp](beam230.cpp) strengthens beam221 in the corner with both endpoints outside the central window. Take an arbitrary split of the o exterior positions. At the current root, let a,b count possible corner endpoints on each side so far from the root that doubling the distance reaches beyond that end of the full board. A projection with both endpoints in these ranges has at most one negative term. If there is another positive term besides the nearer one, it must be terminal and the two positive terms together with the root have unequal consecutive gaps. Pay for this row instead by the effective-plus-terminal or two-terminal charge already present. A corner row has no other central term than its root, so every positive central mask used there passes. A repeated pair in that terminal charge, including a collision with the old usage, would force a common unequal-gap triple.

All remaining rows in this subcorner project to a triple. Their measured length is at least four. A true exterior point on the left is private at the root and the fixed left endpoint, since a repetition would require the unavailable left double in the common progression. A true exterior point on the right is private at the root and fixed right endpoint for the same reason. Thus the ab pairs cost at most ℓa+(o−ℓ)b for exterior split ℓ on the left and o−ℓ on the right. Allow all pairs in the rest of the corner. Take the maximum over splits and the minimum with the old angular count. Projection estimates with general L≥4 in [match243.md](match243.md) can divide this extra term by L−3.

## Strip witnesses and the exceptional position

In [pier231.cpp](pier231.cpp), [pier239.cpp](pier239.cpp) and [pier241.cpp](pier241.cpp) subtract the already forced strips before charging the absent rectangle of a regular candidate or singleton projection. Its nearest distances i,j to the pivot, truncated at Q with an absent side given distance Q, must satisfy

    max(0,i−r) max(0,j−s) ≤ H.

A positive r was attained by a row missing every point from p−r+1 through p+Q−1. No regular candidate may lie entirely in that interval. The analogous restriction comes from s. The fee on a pair of exterior positions can use an actual ordinary interval avoiding the exceptional position. To force it, count cells of length through t inside the square, outside the strips and avoiding the exceptional position. As soon as their number exceeds H at least one is actual. Rounding H up to a multiple of four throughout only weakens all three tests. The pair fee and exceptional positions themselves are as in pier225.

## Ordinary length three

For the ordinary candidate count use length **at least three**, independently of L. This is explicit in [pier238.cpp](pier238.cpp), [pier239.cpp](pier239.cpp), [pier240.cpp](pier240.cpp) and [pier241.cpp](pier241.cpp). Their corresponding older versions 224, 231 and 235 started at L. The following reconciliation applies to their use on the branch-one lists at L=4 only.

Any actual ordinary interval of length three through p is admissible for the actual exterior-label count M, and all its ordinary superintervals remain admissible. Indeed they still meet every required member and mask. The absent rectangle can only decrease. In the multi-label charge an enlarged interval gives more available hits or meets an exceptional point, so the bound never decreases. There are at most three length-three intervals through p. When A,T≥5 and the actual z is at least three, some three uncovered cells are contained in the far three-cell strip of the upper set. More precisely, either the last row contains at least three uncovered cells, the last column does, or their union already contains the rightmost two of the last row and uppermost two of the last column. In every case there are three distinct uncovered cells with both distances from p at least two. These cells contain every possible length-three interval through p. If a length-three interval actually occurs its three longer supersets therefore supply enough distinct unused admissible cells in the length-at-least-four calculation.

Alternatively an actual length-three interval with side distances i,j has at least (A−i)(T−j)−1 proper superintervals, hence at least AT−2 max(A,T)−1. If z+e≥2 max(A,T)+1, this already supplies at least AT−z−e admissible ordinary cells of length at least four. If no length-three interval occurs the old calculation is sufficient directly.

The counts z,e for these padding checks are the original exact leaf coordinates, before any grouping. Running

    python3 -IBu padding238.py slice52l.log rem52i.log slice52m.log >pad238.log

isolates the 532 entries for which neither simple padding test was used. They were all discharged with the corrected candidate count by

    sh make238.sh
    python3 -IBu split225.py pad238.log 0 1 --partial --engine 238 --fast84 --fast104

See [pad238.run](pad238.run). The same padding argument applies if the older mode tests were applied with upper bounds on z,e, since these admit every candidate admissible at the exact values. All new uses outside these reconciled lists should invoke a corrected version.
