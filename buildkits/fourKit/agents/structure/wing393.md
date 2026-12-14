# Diagonal ordinary counts for the odd four-member case

Use the setting of [wing390](wing390.md). This note applies to [axes393.py](axes393.py), [block393.py](block393.py), [wing393.cpp](wing393.cpp), [cover393.hpp](cover393.hpp) and [wing393.py](wing393.py). It includes both odd-intersection branches and the exact case h=k=4. The task list uses 23≤n≤36. The native calls made here always use the actual two endpoints of the ordinary union.

Build and generate the replay arguments for an example range with

    sh make393.sh
    python3 -IBu axes393.py --tasks 29 28 27

For each line of four integer arguments run `python3 -IBu axes393.py` followed by those arguments. Every line requires a total PASS record. The first integer is n, the second the exterior count, and the last two specify an inclusive interval of possible left arm sizes. The individual records include the number L of positions strictly to the left of the ordinary union. Grouping six or more trials per task is a scheduling choice. Reflection lets us take the inclusive arm sizes A≤T. For equal sizes it suffices to take L at most half the exterior count. When the ordinary union is nonempty its length is at least four. This is why only exterior counts 0 through n−4 occur.

## Direct thresholds

For the small-family branch use the minimum-five charge of wing390 to obtain 13n−81 for crooked members of length at least five. Reserve thirteen additional members for length four. For the large family use the proof of wing339 with the ordered direct bound of [paircost](../pairs/gap22/paircost/README.md) at minimum length four. The first case has eleven pair charges. Their prior exclusions sum to

    (0+1+2+3)+(1+2+3)+(2+3+4)+3 = 24.

This is three partner lists and one final pair so the sum of exceptional units is at most four. In the second case the three by three matrix of charges has prior counts i+j for i,j from zero through two, and the two remaining pairs each have three prior exclusions. Again the sum is 24, and at most five exceptional units occur. Both estimates are at most 11(n−3)−24+5=11n−52. The orders of the partners may be chosen separately for each list. The proof of at most one exceptional unit per list uses n≤36.

For a fixed pivot p, geometry in block393 counts the largest number of available progressions at each step d≥2, retaining at most two length-four progressions per residue in the large-family calculation. A progression with left endpoint x≤p has its first possible right endpoint for length at least five at max(x+4d,p+((x−p) mod d)). Denote the two sums for the respective minimum lengths by R₅ and R₄. Therefore every ordinary count at most

    B(n) − max(13n−68+R₅, 11n−52+R₄)

already gives the desired total. If this threshold is negative, the positive-ordinary test begins at one. The no-ordinary case is supplied independently in wing390. The total number of cells of length at most three is the short(A,T) function in block393. These cannot be ordinary members. This proves every omission made while generating the task list.

## Coverage of the missing-cell count

Write q for the number of cells that are not ordinary members, z for uncovered cells and e=q−z. Both axes of the A by T grid are covered. In particular z≤(A−1)(T−1). Also e≥min(3,A)+min(3,T)−1 from the short cells on the axes. Start with q between short(A,T) and AT minus one minus the nonnegative part of the direct threshold.

Each box stores intervals [l,h] for q and [lo,hi] for z. Tighten l and hi by the short-axis inequality. The native test takes maximum z equal to hi, maximum e equal to h−lo, lower bound q equal to l and upper bound equal to h. In particular h may be sharper than the sum of the two separate upper bounds. This upper bound replaces z+e in all necessary missing-cell tests. The ordinary product lower bound uses max(0,l−(h−lo)) as a lower bound on z. If the test is inconclusive, split one of the two integer intervals into disjoint inclusive pieces. The explicit stack covers every remaining pair of integers. At an unresolved singleton, or if an optional diagnostic limit is reached, the group fails. No such limit is selected in axes393.

The C++ code also accepts lower bounds on the guaranteed arms. In this replay these are exactly A,T. Consequently the original arm arguments hold. In particular when the pair of interest is on one arm, all points from that arm endpoint to the pivot are occupied for the unspanned test. A cell completely on that arm is covered. The maximum candidate count in simultaneous compatibility additionally uses (i+1)(j+1)≤AT−z for each covered cell (i,j), by passage to subintervals. An incompatible lower covered prefix and forced uncovered suffix reject the tuple.

## Fallback

The two original branches and their regular charges remain available. If the special large-family proof is inconclusive, one may apply the triangle and chord calculation at minimum measured length five with a larger reserve for the entire four-member family. Its real incidence Gram matrix is the identity plus the all-ones matrix plus twice the sum of the all-ones blocks on equivalence classes for equality or intersection size three. This is positive definite, so at most n rows occur. For even n the number is at most n−1. Indeed with n rows the Gram matrix modulo two is I+J, invertible since J²=0 in that case. But all rows have even weight and thus cannot span the full n-dimensional space. This proves the fallback reserve. As before the ordinary count may include four-point members already reserved.
