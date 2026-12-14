# When the board extends past the ordinary intervals

The same projection argument allows a nonempty exterior in the setting of [match241.md](match241.md). Use 4≤L≤8 for measured nonordinary regulars and crooked rows. Use length at least three for ordinary intervals. Every position has an avoiding member of size at most h, where 3≤h≤10. Let J be the ordinary union and o=n−|J|, with 0≤o≤10 and 2o<|J|. All coordinates, Q and strip conventions are relative to J. Compute the strips from all measured crooked rows. Use [pier225.md](pier225.md) with h in place of k for the contribution from crooked rows whose projection to J is a progression, net of regular losses. Only the maximum allowed avoiding length is needed there. As in [match241.md](match241.md), subtract the strips from the absent rectangle budget and require every regular candidate to hit the strip witnesses. These checks are in [pier241.cpp](pier241.cpp). In particular, the ordinary candidate loop starts at length three.

The remaining crooked rows have crooked projections. They are distinct even after projection. In the first argument of [match241.md](match241.md) work with these projections. Consecutive terms and privacy of nonprogression triples still hold inside J. The following changes account for the possible points outside J. The length tests on the two interior rays initially allow o additional points.

## Cliques of incompatible ray lengths

Take the right endpoint f of a two-ray projection in root coordinates, with 2f>R. The negative distances are x,2x,..., where x≠f. For a threshold t between 2 and L−2 first consider projections with at least t negative points. Two distinct distances x,x′ cannot both be used if

    lcm(x,x′) ≤ t min(x,x′)  and  lcm(x,x′) ≠ f.

Indeed the least common multiple would be the first negative distance in the intersection, whose first positive distance is f. The three consecutive common terms must be in progression. The same argument applies in the full board, since the positions in J are consecutive there. At each t cover the eligible distances with cliques of this conflict relation. Require tx≤l. Process in descending order, placing a distance in any compatible existing clique or starting a new one. Every suffix thus receives a valid upper bound. The code limits a clique to eight entries, which can only increase the bound.

Each projection with fewer than t negative points needs at least L−1−t exterior points. Among the rows at c,f a repeated exterior point must lie in a common progression of step f because c and c+f are consecutive. Beyond the positive arm there are at most floor((R+o)/f)−1 possible such positions. Beyond the negative arm allow floor((l+o)/f)−floor(l/f) more. The latter term can be omitted when t=2 and f≤l. Indeed in that case the only negative point in the short projection has distance x≠f, so the first negative extension at distance f is impossible. Call the sum of the allowances E. When L−1−t−E is positive, at most floor(o/(L−1−t−E)) short projections can occur, by privacy of the other exterior positions. Add this to the clique count and take the minimum over usable thresholds and the original simple charge. The difference of consecutive suffix bounds gives the layer price.

For corner pairs also consider a hypothetical split of the o exterior positions into a left part of size b and a right part of size o−b. Suppose there are u left endpoints too far to double anywhere on the full left arm from this root, and v corresponding right endpoints. The uv pairs of this kind can only give projections of size three. In such rows each exterior point to the left is private at the root and its nearest left endpoint. Otherwise the progression through those two consecutive terms would need the unavailable double. The same holds on the right. Allow at most floor((bu+(o−b)v)/(L−3)) rows for these pairs, add all remaining corner pairs and maximize over splits. Independently take the previous angular bound.

## A single terminal term

For the class with effective f and sole terminal y use eligibility

    2(T+i−Mᵢ) > max(l,R)+o.

The disjointness after deleting c, c+y, c−y now holds on the full board as neither double is possible. Count the reflected position as possible whenever T+i−Mᵢ≤l+o. All those positions remain outside the central window, so the avoiding-witness bound on the number of large classes remains valid.

For a class whose rows have size at least N, use thresholds t=2,...,N−3. Rows with at least t negative points in J have distinct first distances at most floor(l/t)<y. All other rows require at least N−2−t exterior points. At most one exterior point is available to more than one row, namely the reflection, and this can happen only if l<y≤l+o. The code rounds this indicator upwards using the whole possible interval of y, writing the result as I. Clip the class price by

    floor(l/t) + floor(o/(N−2−t−I))

whenever the denominator is positive. This applies at N=L and to the subfamily forced to meet eight disjoint petals with N=8 in the first-large-class argument. An exceptional row hitting the earlier reflected position is still allowed separately. A later row in the same orientation avoids the earlier terminal position except when the actual terminal positions coincide, because these positions are in J and the terminal segments are nested.

## Nearest groups and integration

For a projected crooked row with nearest anchors in the central window, let the core be the maximal consecutive run on their grid, in the full row. Intersecting the core with J gives the maximal run of the projection. Every private position inside J is still private in the full group. The number of additional private positions outside J summed over all groups is at most Ho. A group is charged once against the downset of area H and each exterior position is private within it. Thus the double price for the number of these rows is the inside label price plus Ho plus the number of rows with a single private position in total. Such a singleton position must lie in J.

For a right singleton the run in J cannot extend further to the right of p+j. Otherwise the interval reaching the right end of J would force the extra onto that run. The run in the full board may extend to the right only if j+g≥T, g=i+j. Its length is thus bounded by

    2 + floor((A−1−i+o)/g) + [j+g≥T] floor((T−1−j+o)/g).

Require this to be at least L−1. Cores of other singleton groups at the same gap in this orientation have different residues and cannot hit these interior right singleton positions, even if their runs extend outside J. This gives the same h allowance as in [match241.md](match241.md). The ordinary price using one inside label per row remains available independently.

Run the two build commands

    sh make241.sh
    sh make243.sh

Use the same API as match241, replacing the import and function by match243.apply. A target may include an independently justified bonus. The wrapper requires an exact board and exact exterior count and permits intervals of the remaining parameters. It returns False for unsupported cells. The compiled calculation uses the price at t=4 in [pier225.md](pier225.md), so it uses no previous direct bound. The positional matching charges use [beam243.cpp](beam243.cpp).

## Comparisons

The illustrative test programs [survey241.py](survey241.py) and [survey243.py](survey243.py) compare at the same regular and progression-projection allowance with the earlier [beam230.cpp](beam230.cpp). They use a single empty mode. They enumerate every largest square and strip pair for two specified geometries at each n from 21 to 58, k=4,5, h=5 to 9 and each of three branches. These points do not establish a complete range. The reported target is the existing Slender budget without additional bonuses.

    python3 -IBu survey241.py 21 58 --fast84 --fast104
    python3 -IBu survey243.py 21 58 2 --fast84 --fast104

With no exterior positions the number meeting target was 2060 of 2280 versus 422 for the earlier estimate. With two positions the result was 1235 of 2280 versus 166. These compare the projection estimates in isolation, not the full library of previous bounds.
