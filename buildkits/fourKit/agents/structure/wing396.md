# Compressing the odd four-member case

[axes396.py](axes396.py), [block396.py](block396.py), [wing396.py](wing396.py) and [wing396.cpp](wing396.cpp) use [cover393.hpp](cover393.hpp) and the diagonal replay of [wing393](wing393.md). For this version require 23≤n≤29. The commands for the lower part of that range are

    sh make396.sh
    python3 -IBu axes396.py --tasks 26 25 24 23

Run each four-number group with `python3 -IBu axes396.py` and the four arguments. The empty ordinary case remains that of wing390.

## The two-class reduction

Call a triangle three four-members intersecting pairwise in singletons, with all three singleton intersections distinct. As in wing311, equality or intersection size three is an equivalence relation on the four-members. Distinct classes intersect in one point, meaning every row of the first class has singleton intersection with every row of the second.

Suppose no triangle occurs. There are at least two classes by wing311. If there were at least three, choose representatives from three classes. Their pairwise intersections must be the same singleton a. Replacing any representative while fixing two others shows that every four-member contains a, contrary to the existence of an avoider. Thus there are exactly two classes.

If they have at most eight rows in total, reserve eight and use the chord test of wing390 at minimum measured length five. Otherwise one class has at least five rows. It must consist of extensions D+u of a fixed progression triple D. Indeed two initial rows in the class have the form D+x,D+y. Either every row extends D, or a row contains exactly two points of D and x,y. In that event no third extension of D is possible, and the whole class consists of four-subsets of a five-set. Five such rows would force all triples of that set to be progressions, which is impossible.

Let U be the extension set, of size at least five. A row of the second class must hit D in exactly one point and miss U, since otherwise it would need to contain all of U or fail a singleton intersection. Two different points of D must occur as such hits, by avoidance. The corresponding rows in that class therefore have the form E+d,E+e with E a progression triple disjoint from D and U. Every further row of that class has to contain E by meeting one of these two rows with different singleton hit in three points. Thus the second class consists exactly of E+v for v in a set V of two or three points of D.

Charge the crooked rows of size at least five hitting both D,E by first hits on D and E. This costs at most 9(n−4)−18+3=9n−51 by ordered first hits, and the implementation can use the smaller joint charge. All remaining such rows that miss D must contain U. Their count is at most n−3−|U| by [the common progression count](../pairs/fixed-pair.md), since if two or more occur every one contains the minimal progression through U. For one or fewer the bound is immediate since U misses D and E. The analogous count off E is at most n−3−|V|. Adding all four-members cancels |U|+|V| exactly. The total additional cost is at most 2n−6.

This is the test family. Enumerate disjoint candidate triples D,E and a pair of extensions d,e of E in D. There must be at least five different potential extensions u of D outside E for which the three selected witnesses E+d,E+e,D+u preserve the necessary ordinary and regular inequalities. Reject a configuration if there are fewer. The candidate generation based on the initial minimum-five charge is still valid because the total charge in this alternative, even including all short rows, is at most 11n−57≤13n−81. When triangles are present the original reserve of thirteen, or the full incidence rank bound on fallback, applies directly to the triangle test.

## Faster large-family search

The direct large-family test still uses the two alternatives of wing339. For the paired singleton case write D={d,e,f}, with selected witnesses D+a,D+b and X=d+K, Y=e+H where K,H are triples. Neither contains a,b or points of D. The common positions of K,H form a singleton or a progression triple. Use the average of the two charging orders d,e,f and e,d,f from wing345.

In the contribution of X, let p be the cost through e via X with no exclusions, q the cost through e off d via K, and r the cost through f off d,e via K. The raw contribution is at most

    min(p,P+q)+q+r,

where P pays all crooked rows through both d,e. Initially P is the pair price. Once a,b are selected use also the mandatory-witness reduction num from wing390 with D+a or D+b. The same applies to Y with d,e exchanged. For y in K∩H, one can begin the list K at y and bound its first class by num for e,y with d excluded and witness Y. The two other positions have two prior exclusions initially. This justifies detail, and the symmetric bound applies to Y.

For each list store the raw contribution and the net contribution after subtracting its own single-witness loss. Lists are sorted by decreasing net contribution. The sum of two net contributions is an upper bound after deducting twice the actual regular loss since that loss dominates both component losses. Likewise the maxima at a common y may each be reduced by any known joint lower bound on loss. This gives the early exits in pairgroups. When both lists are fixed, only their least common position need be examined as y. All surviving cases use the joint loss and order tests of wing390. The trial cap is imposed only after the cheaper inequalities.

## Caching the regular intersections

For n≤29 there are at most 23,751 candidate four-subsets. At a step d≥2 and one residue, the grid length is at most fifteen. Its intervals containing the pivot number at most 8·8=64 even before removing short ones. Thus one unsigned 64-bit word suffices. Step sizes satisfy d≤9. The code stores each generated witness's compatible interval mask at index d(d−1)/2+j for residue j, including the joint missing-rectangle test of wing335. Intersect these masks for simultaneous witnesses and retain the at-most-two regular four-members rule as appropriate. The sums use the compatible residue bound modulo twelve as in phase. This is valid in the tighter tests as well. All mask lookups use the increasing four positions of a candidate in the present generation. A work limit is always treated as inconclusive.
