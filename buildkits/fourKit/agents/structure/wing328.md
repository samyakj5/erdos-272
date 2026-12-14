# Small witnesses and regular costs

This supplements [wing305](wing305.md), [wing311](wing311.md), [dual314](dual314.md) and [dual318](dual318.md). Versions 320, 322, 324 and 328 cover the first branch for k=h=4. Versions 321, 323, 325 and 329 cover both second-branch alternatives. In the first branch, pairs and multiple triples are processed separately before using the size-four pair estimates below. Where a unique triple occurs the subsequent estimates reserve its cost separately.

## Counting rows on smaller boards, versions 320 and 321

For the doubled prices of dual314 and dual318, the n−2 unspanned-position allowance falls by b when b specified positions are excluded. Every credit for a mandatory occupied position in a nonempty exceptional group remains valid, because that occupied position then cannot itself be excluded. The other summands may stay unchanged. The array `body` records the numerator of these bounds at length four, initially 2(n−2). One may take the smaller of the usual pair price and floor((body−b)/2).

There is another use for the length-five bound when just one position t other than the anchors x,y is bad, meaning its minimal hull has fewer than two terms in the mandatory interval [a,b]. The only additional payment required at length four is for a row with just one unspanned position and no good spanned position besides the anchors. It must be precisely {x,y,t,v}, with v private. All fully spanned rows are already covered by the general exceptional-row payment in dual314. Therefore add r to the numerator if at most r choices for v are possible. Using the rounded-down length-five count plus ceil(r/2) is conservative. In particular:

* If t is excluded, use r=0. If an actual witness W is disjoint from {x,y,t}, v must belong to its list of available positions.
* For twins x,x′ contained in exactly the same four-members, a class containing x while excluding x′ has minimum size five. For a class through x and y with y in a common avoider of the twins, if t differs from x′ then v must be x′, so r≤1.

The array `single` records the bad point for a strict length-five improvement. When that improvement is already available at length four, the auxiliary test is unnecessary. The additional procedure `cheap` just uses a prescribed first-hit ordering of one of the actual witnesses. Each through class is charged by the least available star bound or the sum of pair bounds against another witness missing that position.

## Indexing short avoiders, versions 322 and 323

For each x and pair y,z, `peak[x][y][z]` stores the largest S(x,W,0) over candidate witnesses W missing x and containing y,z. The array `net` maximizes the same expression less the regular loss of W, allowing zero. For the second branch, a witness avoiding the common point must hit both disjoint triples. Thus maximize over the nine choices of one point in each triple. In the first branch partial case, an avoider of b either contains a or misses both. In the latter case use the same test on the two disjoint pairs. In the former use cap[a][b] plus the partial price at b excluding a, and likewise the loss-adjusted version. An indexed list for a single point holds at most binom(57,3)=29260 entries.

## A window for a private position, versions 324 and 325

Take any anchor pair x<y, gap g, a guaranteed actual ordinary I containing [a,b], and the good positions of dual314. There is no restriction now on the number of bad positions. Put S equal to the two anchors and **all** bad positions. If a row has exactly one unspanned position v and no good spanned position besides the anchors then it lies in S∪{v}. In particular v must lie in every actual ordinary avoiding S. Privacy allows charging each such v once.

Write i,j for the distances from the pivot p to the nearest points of S on each side, truncated at A,T as usual. For any 1≤r≤i, 1≤s≤j, the r by s rectangle of candidate intervals about p misses S. It has at most q=e absent cells if (A−r+1)(T−s+1)>z, and at most q=e+z in any event. For rs>q some member exists. If u,v are the shortest left and right reaches among these actual intervals, then

    rs−(r−u)(s−v) ≤ q.

Their common intersection has size 1+u+v, thus at most the maximum of

    1+u+floor((q−us)/(r−u))

over 0≤u<r with us≤q. Minimize over subrectangles and n. The table `pin` computes this by including the corresponding previous row and column. Add this many to the doubled price for length four when any bad position exists. When there is at most one bad position the length-five price may omit this term.

For rows with just one unspanned position in [a,b] and at least one good spanned position, the incomplete-trace argument of dual318 still applies to that good position. It uses only the presence of this one good spanned position, the trace on I and the fact that at most one position of the row is unspanned. Thus the charge is at most J when the common-overlap test in dual318 succeeds, and always at most the divisor sum of dual314.

For fully spanned rows use the unrestricted exceptional classification of [bridge305](bridge305.md). Each nonempty extension group of step d and specified side uses its first exterior position x−d or y+d. Thus its doubled price can deduct one for the occupied position and one more if that position is outside [a,b]. The extension groups are disjoint in these marked positions.

A row with multiple maximal rays is assigned a missing order t dividing g having at least two distinct prime factors, all of whose proper divisor rays are present. It can mark an occupied interior position x+g/u for a proper divisor u>1 of t. We may choose these marks distinctly for all possible t. If g has two distinct prime factors, fix one p and assign u=t/p. If g has three, then g≤57 forces g=30 or 42, a product of distinct primes p,q,r. Assign pq,qr,rp to p,q,r respectively, and pqr to pq. Gaps with fewer factors require no marks. Consequently each multiple-ray row costs only one extra in the doubled budget. This proves the formula in `marked`. When all positions are good the full formula of dual318 is also separately available.

## Regular loss from the size of a star, versions 328 and 329

Let Dₓ be the actual number of measured crooked rows through x. For every actual regular member U missing x,

    Dₓ ≤ sum over y in U of cap[x][y].

Count the ordinary candidates missing x whose right side is at most t. If more than z+e of them exist, or more than e among those certified covered, one exists in the family, so Dₓ≤t. This is the first update of the star bound in `rootDiscount`.

Suppose Dₓ=t. A nonordinary regular candidate missing x with price less than t is impossible. Recompute the regular allowance Hₓ(t) using only the other candidates. As before, maximize per step over residue classes and limit four-term regulars to two at each step for the second branch. Then the actual nonordinary regular loss L satisfies

    L ≥ H−Hₓ(t).

Maximizing t−(H−Hₓ(t)) up to the star bound controls Dₓ−L. This can improve `opt[x]` and also the loss-adjusted charge for a subfamily through x with a previous exclusion. Inverting the monotone table gives an upper bound Fₓ(L) for Dₓ. The price `jointscore[x][y]` for the union of two through classes, less their single common loss L, is bounded by the maximum of

    Fₓ(L)+Fᵧ(L)−L,                  0≤L<256,
    star[x]+star[y]−256,            for larger L.

The star bound is at most 4n−14<256. The regular-loss range may be larger, hence the separate last term.

The procedure `standard` is another explicit ordering for the simultaneous-witness estimate. Use a pair of known witnesses, charge their common positions first, and then the two disjoint lists in either order, always excluding prior hits. For a repeated hit forced into a common progression P in the `Order` estimate of wing311, the rows after removal of private hit positions are also bounded by the least ordinary pair price among pairs in P. Add the number of available list positions for the removed rows. This gives an additional independent price.

## Replay

Use the prerequisites of wing305 and wing311. For the latest two versions add make328.sh, wing328.cpp, wing328.py, range328.py and the corresponding 329 files. For example,

    sh make328.sh
    sh make329.sh
    python3 -IBu tasks305.py 45 46 47
    python3 -IBu tasks311.py 45 46 47
    python3 -IBu range328.py 45 2 22
    python3 -IBu range329.py 46 6 20

Task lists, arm ranges and failure conventions are unchanged. A pass certifies only the specified arms and branches together with the explicit raw skips proved by the task generator. A time limit, missing log, nonzero unresolved count or printed FAIL is not a proof.
