# Projection to the ordinary union

The extra estimate here applies to k=h, with every point missed by a member of size at most k. Fix the threshold L≥4 for measured members and write J for the ordinary union. We count measured crooked rows and subtract the shortfall in measured nonordinary regulars from the standard per-step allowances. The argument permits k=4 or 5. The concrete harness [patch225.py](patch225.py) uses only k=h=4 and branch one.

Use the ordinary geometry of [balcony.md](balcony.md) and [cells198.md](cells198.md), including the largest covered square of side Q. Thus J has length w=A+T−1, p is at position A−1 in J indexed from zero, and o=n−w. Let z be the number of uncovered opposite pairs and e the remaining number of absent ordinary cells. The calculation permits upper bounds on both. We require 1≤o≤10 and 2o<w. Each measured crooked X has a nonempty projection P=X∩J because it hits every actual ordinary interval. Split the count according as P is a progression or is crooked.

For any of the short steps d, we can split on whether a measured regular progression lies inside [p−Q+1,p+Q−1]. Either none does, or we specify the residue of one such progression, in coordinates p−x. In the latter case every member meets this central residue mask. This dichotomy is applied successively only where needed. A prefix of such decisions is called a mode below. In particular an empty prefix imposes nothing.

## Progression projections with one exterior point

Every X in this part has at least one point outside J. Suppose there is just one, y. Then P is a progression of length at least L−1. At a fixed step d and label y, any two such cores intersect in at most one position. Indeed otherwise their intersection contains consecutive d-terms. The common progression of the original rows must have step d and connect these terms to y. The first common point toward y is the near endpoint of one core, so appending y makes that entire row a progression.

A witness of size at most k avoiding y hits every such core. At most two cores on any fixed step can contain a given point, because three intervals of length at least two through that point would overlap on a grid edge. Thus at most 2k cores at that step carry this label. They occupy at most k residues.

For each residue compute an upper bound cᵣ on the number at a label by interval packing. An eligible core meets all prescribed positive central masks. If its nearest distances on the two sides of p, truncated at Q and using Q for a missing side, are x and y, then xy≤e. Indeed the rectangle of ordinary intervals missing this core in the central square is absent. This test includes the value zero if p itself is present. The two tests are preserved under enlarging a grid interval. Within the residue choose the first possible final term of an eligible core beginning at the first grid point. Restart at that final term and continue. This maximizes the number of eligible intervals overlapping at most at endpoints. In any packing the first interval could have started at the initial grid point, and taking the earliest possible end never reduces the available remainder.

If two exterior labels are used at this step, cores at different labels must intersect, so all cores use one residue. Write c=min(2k,max cᵣ). If all cores at each label pairwise intersect, there are at most o min(2,c) rows by the interval property. Otherwise two disjoint cores at one label force all cores at every other label to span the two facing endpoints. There is at most one at each such label. Thus in the common-residue case allow

    max(o min(2,c), c+o−1),

using zero when c=0. The other possibility is one label on several residues. Allow min(2k, sum of the k largest cᵣ). In this case every measured regular progression of this step contains the exterior label, since otherwise it could not hit cores on different residues. At d=1 only the common-residue estimate is needed.

## At least two exterior points

Divide the exterior into ℓ positions to the left and o−ℓ to the right. We assign each row to a pair of exterior points. A fixed pair supports at most the number of further available positions by the [fixed-pair theorem](../pairs/fixed-pair.md). The bounds below reduce this number by using a member W that must be hit. We use ordinary intervals and nonordinary regular members for W. A repeated hit means a position of W belonging to two rows assigned to this same pair. At most |W| rows use a hit that occurs just once. If only hits in J are possible this contribution is at most |W∩J|.

### Exterior points on just one side

Reflect if necessary and suppose all lie on the left. Select the two closest to J, at y=−i and z=−j, i>j≥1. Other exterior points lie strictly before y. Allow w+ℓ−i rows initially. Set d=i−j and a=2z−y=i−2j. Use the reduction when W contains neither selected endpoint, no point before y, and does not contain a.

Any repeated hit x in J forces a common progression through y,z,x. There is no intervening point between y,z, so its step is d and it includes a. If a<0 this is impossible since z was the nearest exterior point. Otherwise it includes both a and a+d because x≠a. Write b for the step of P. It divides d. For b<d the point a+b is private in this pair class. Another row sharing it would need step d in their common progression. This accounts for at most d−1 rows. When b=d the interior starts at a and continues the progression. The exterior trace must then be crooked since a progression there would make the original row a progression. These crooked exterior traces are distinct and have progression intersections containing y,z, by restriction to the left interval. The fixed-pair theorem allows at most ℓ−i of them.

The resulting bound is |W∩J| plus an extra fee. The fee is zero if a<0, and d−1+ℓ−i otherwise. We call a the exceptional position.

### Exterior points on both sides

Select the nearest exterior point on each side, y=−i and z=w+j−1. Let g=z−y. The initial bound is w+o−i−j. Use the reduction when W misses y,z and the midpoint if integral. The midpoint is the exceptional position. For odd g the implementation may conservatively treat −1 as exceptional.

A repeated hit forces the common progression to split the gap g into q≥3 equal steps D. For an interior hit this follows by excluding the midpoint. An exterior hit beyond y or z is less than o from the corresponding endpoint, whereas g>2o. All q−1 intermediate terms lie in J since these were the nearest exterior positions. Thus the step b of P divides D.

First suppose that the restriction X′ to [y,z] is crooked. Then b<D and N=g/b has a proper divisor q≥3. In particular N≥6. The interior includes all the b-grid terms from index D/b to index N−D/b. It contains the two consecutive terms at indices floor(N/2) and floor(N/2)+1, since D/b≤N/3. Two such rows with the same b have these two terms in their common progression, forcing step b and the full run from y to z. This contradicts the crooked restriction. Hence allow one row per b dividing g with g/b≥6 and a proper divisor at least three.

Next suppose X′ itself is a progression, of step b. Choose an extra exterior point beyond y or z off the maximal consecutive b-run through X′. Such an extra exists because X is crooked. For fixed b it is private among these rows, as a common progression must continue the full b-run. If the extra is at distance v from the corresponding endpoint and b does not divide v, it is private even across different b. Indeed a progression inside X through y,z would have step a multiple of b, since its terms between y,z must lie in X′. Otherwise b is a proper divisor of v, since equality with v would just extend X′. Thus each exterior position of offset v permits at most

    max(1, number of proper positive divisors of v also dividing g)

such choices. Sum over offsets 1 through ℓ−i on the left and 1 through o−ℓ−j on the right. This and the preceding count of eligible b give the fee for this pair. Allow |W| plus the fee.

## Simultaneous prices

[pier224.cpp](pier224.cpp) first caps each pair using the least t for which more than e possible intervals through p of length at most t inside the square miss its exceptional position. At least one such interval is actual. Also use the size of any prescribed central residue mask missing the exceptional position. These witnesses lie in J. A rounded-up value of e is sufficient throughout the exterior estimates.

For each possible measured regular W, sum the pair bounds, taking the smaller of the applicable bounds and the existing cap in each class. This is a ceiling on the total M of rows with progression projection and multiple exterior points. Any actual W must have ceiling at least M. Also require the central masks and the same missing-rectangle test as for a singleton core, applied to W∩J. When a step was declared absent in the central window, remove exactly its candidates lying entirely inside the window. A regular W must itself intersect J, including when it is ordinary.

For each exterior split enumerate the trial ceiling B from the sum of the pair caps down to zero. Include all W with ceiling at least B. For the choice B=M this includes all actual measured regulars. At least AT−z−e eligible ordinary intervals through p must remain. At each other step d the actual regulars are intervals in a common residue with a common grid point. Maximize the eligible count through any point to give the regular estimate, less the usual step allowance. Sum these signed differences over d to get R. For the joint singleton and regular price S, take the better upper envelope of the two alternatives at each d. Add the common-residue bound to the unrestricted grid maximum or add the several-residue bound to the maximum through an exterior point. Again subtract the step allowance, and include the d=1 singleton allowance separately. The candidate interval counts are updated as B descends. The regular allowance at step d is the maximum through a point of a grid of ceil(n/d) terms, for lengths at least L.

We may know a direct bound C for all the crooked rows, and a separate bound P₀ for just those with crooked projection. For each t=0,1,2,3,4 the net count after regular shortfalls is at most

    floor(((4−t)C + t P₀ + max[(4−t)R + t(B+S)])/4).

Here the maximum is over the exterior splits and ceilings retaining enough ordinary candidates. This follows by adding the two inequalities with weights 4−t and t at the actual split and ceiling. Take the least result over t. Keeping the two terms at the same ceiling avoids combining a large number of multiple-label rows with a regular supply incompatible with that number.

## Crooked projections

Such projections are all distinct. Two identical projections would be the restriction to J of a common progression. In fact any crooked triple of consecutive terms in a projection is private, since none of its intervening gaps can be filled by intersecting with another row. We apply the strip decomposition and the root order from [cells198.md](cells198.md) to the original rows. The chosen roots and strip sizes r,s therefore work also for this subclass.

Consider the root c=p−i with i≥0. Let uᵢ count the uncovered partners on the right arm, with u₀=0. Set h=T+i−uᵢ−1. In coordinates centered at c, positive positions after h are terminal. The nonpositive terms of a projection assigned here form a ray of consecutive multiples ending at zero. The terms from zero through h form the analogous positive ray. All positive terms, even the terminal ones, form a progression if there are at least two. Indeed earlier roots include every position between c and p, including p when i>0. Thus all positive terms in the projection lie strictly right of p and are covered together by an actual interval reaching the right end of J.

There must be a positive term. Call the nearest positive distance f. If there is a nearest negative distance x and x≠f, the three consecutive terms −x,0,f have unequal gaps. This charges just one opposite pair, uncovered by any actual ordinary interval, and used at most once at this root. In every other case the negative ray is empty or has step f. The projection is crooked, so the first two positive terms f,y exist and y≠2f. The second is terminal, since otherwise the effective ray would force y=2f. The pair f,y is private at this root because 0,f,y are consecutive with unequal gaps. These are all cases. At a root to the right of p use reflected coordinates.

For each noncentral root let j be the number of earlier roots. They are at positive offsets 1 through j. If f is effective and y terminal, there must be

    j < f ≤ min(h, Q+i+floor(H/i)),

where H=e−Q(r+s)+rs, by the extra strip rectangle of [corner170.md](corner170.md). Index right terminal positions by k′ starting at 1 at the far right end, with position p+T−k′. For any k′≤uᵢ we may bound h by T+i−k′−1. For the charge at this terminal position count all allowed f above, checking each required central hit among the negative f-ray, zero and f. Also include k′−1 possibilities to pay for pairs of two terminal positions, counted at the nearer of those positions. No charge occurs here if i=0.

For the nearest unequal-gap pairs both endpoints cannot lie in the central window. Use each uncovered pair with one endpoint in the central window as follows. If the far endpoint is on the right, write the central endpoint as p−a, with 1≤a<Q. For any potential root between them, exclude an earlier root as the central endpoint. The central terms of the projection consist of a run through this endpoint and the root continuing only toward the left. This follows by intersecting with an actual ordinary interval covering the square. Test the mode's required hits on this run. Include one slot for every root that passes. For the corner where both endpoints are outside the window, the only central term can be the root itself. Count each permissible root there. The corner contribution of the pivot is included just once.

A further restriction at c=p−i with i>0 applies to a far endpoint p+y on the right. Write

    Mᵢ=min(T−Q, floor(z/(A−i)), floor((z−(A−Q)(T−Q))/(Q−i))).

If T−Q>Mᵢ+floor(H/i), a nearest right term cannot have y>Q+floor(H/i). Indeed both y and T−uᵢ would then exceed this threshold, contradicting the strip rectangle. This applies to the corner count as well. The bound Mᵢ is also used to omit all effective-plus-terminal and two-terminal charges when k′>Mᵢ. Reflected restrictions handle a far endpoint on the left.

For projected crooked rows avoiding the selected roots, keep the central nearest groups of cells198. Since the projection itself is crooked, at least one label off the central run lies in J. Use right and left slots in the two directions of [chart203.md](chart203.md). For each terminal position on the right, its available central partners p−a are a suffix of a=1,...,Q−1. Compute the largest number of allowed nearest groups within this suffix for any downset of area at most H. This is the suffix dynamic program in cells198. Add that count to the root charges for this same suffix, which include the charge at root i for the terminal position only when i lies in the suffix.

For each side maximize these summed prices over all nonincreasing suffix lengths as the position moves inward, by total length budget. The two budgets sum to at most z−(A−Q)(T−Q). Maximize over all splits of this budget and add the separately computed corner count. This is [beam221.cpp](beam221.cpp). It uses the two dynamic programs of [frame195.cpp](frame195.cpp) with the new prices. The mode tests use signed coordinates p−x, with residue negation on reflection. The order at equal distance from the pivot is reflected as well.

## Harness

For exact leaves with fixed n,o and arm imbalance, [patch225.py](patch225.py) tests all largest covered squares and all admissible strip sizes by [patch205.py](patch205.py)'s subdivision. It may test several leaves together at their greatest z and e and their least target. A square and strip are skipped only if impossible for each corresponding leaf, or by reflection of equal arms. If a coarse test fails, split the leaves in the wider coordinate and continue to exact deficits. A leaf failing any required chart is returned for a later check. The first fallback is the earlier cheap prefix of [chart205.py](chart205.py). [try224.py](try224.py) uses the unprotected direct root estimate of cloud45 with the exterior group bound half of balcony215. This is C in the combined formula. It uses beam221 for P₀. A successful mode closes its descendants. At failure the next step is split into absence and all possible residues, trying through step three or four. The net assumption in this harness is precisely the existing branch-one target of [patch203.py](patch203.py).

After building the previous native dependencies, the new replay commands are

    sh make221.sh
    sh make224.sh
    python3 -IBu split225.py slice52l.log 0 1 --partial --engine 225 --fast84 --fast104

The output remains a partial check. Reconcile each block digest with the original leaf list and follow any printed misses. The executable bits of the build files are immaterial when using sh.
