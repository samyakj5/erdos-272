# Short avoiding witnesses on the boards from 60 through 69

These calculations use the notation and prior estimates of [bow.md](bow.md), with exact n, k and h. The cases in this note have 5≤k≤6 and k≤h≤10. The final digit of a case is 1 for the first branch, 2 for branch two with all k-member intersections of size one and 3 for branch two with a pair intersecting in k−1 positions. For instance 103 has h=10 in this last case.

## Extending the board range

The entry point [swift60.py](swift60.py) uses [shallows.py](shallows.py), otherwise the same calculation as rapid90.py. It evaluates the lower-step losses of delta70.py and the clipped off-center estimates of off91.py on the actual n, with their lower limits on n changed from 70 to 60. The estimates of [bow.md](bow.md), [strip91.md](strip91.md) use only the input board and sufficient room for the padded prices. With at most 12 partners and 6 previous exclusions we retain at least 60−12−6 positions, more than the minimum sizes in use. In the outer-pair loss of [arc.md](../algebra/arc.md), the 2n slot values are nonnegative since j≤6 and i≤2+ceil(2√n), so the earlier upper limit 2n/25 on j is unnecessary. In [cavity.md](../algebra/cavity.md) the steps tested satisfy d≤9 and L≤1+floor((n−1)/d). The depth and interval tests are evaluated from their integer formulas. Even if no actual grid permits an abundance of outer classes, a contradiction still implies the proposed lower loss.

The same accelerated phase masks as in bow.md work down to n=60. The diagnostic speed70.py includes boards starting at 52. Replay for example

    python3 -I -B swift60.py 60 5 51 52 53

The corresponding scalar program is shallows.py. For the later steps in this note an additional argument --scalar disables the optional phase and envelope acceleration. Use --audit in accelerated runs to check each new grid envelope against the scalar reference.

## Repricing the regular grid losses

[swim60.py](swim60.py) uses [rows60.py](rows60.py) with [flank.md](../algebra/flank.md). Use only at thresholds t=1,2. For other thresholds keep the original prices. Let K be a lower bound on the size of every measured row, which can be smaller than the length L at which regular grid losses begin.

Write F(r) for the minimum-size price at K in delta90.py, now calculated up to r=12, and V=h. If the regular intersection has j≤k terms, its common-hit price at threshold t can be taken to be

    F(V)+(j−1)F(k)−k binom(j,2).

Put c first if present. Every subsequent point has an avoider of size at most k. The first one has an avoider of size at most V even if c is absent. Earlier exclusions and padding apply since the implementation checks every increment is at least 12. With the same central partner price Z as core in flank.md, discount the first class by the positive part of F(V)−F(V−1)−Z. For the subsequent class after i previous hits discount by the positive part of F(k)−F(k−1)−i−Z. This uses only the central pair and charges the remaining partners by the original method.

For an outer class with step d and gap q grid steps, every intersection step through the hits has order dividing d and coprime to q, as in cavity.md. When 2≤d≤9 and either d≠6 or gcd(d,q)>1, all such orders are comparable under divisibility. The private payment argument in [small119.md](small119.md) therefore peels the whole class. Indeed choose a row with largest minimum intersection step. Every intersection with that row has that step, so the union of intersections is a progression, and the row has enough private points to pay its clipped cost. Repeat until at most one row remains and use its size ≥K and clipped cost ≤2. On m available positions we have an upper bound max(0,m−K+2), replacing m−2 plus an exceptional fee. The earlier exclusions giving m are uniform for the class. All interior grid positions strictly between the two hits are absent, and all covered outer positions not congruent to the hits modulo q grid steps are absent as well. Thus cheaper removes the fee and K−4 more from the unadjusted cost, clipping below at zero. Retain all previous ordinary interval restrictions and the prefix calculation.

For each depth band the bound on total outer cost is common to both thresholds. Exclude that band whenever at least one threshold contradicts the required cost after adding the common-hit bound and subtracting its discount. Different bands may use different thresholds. All remaining operations are the original descent for regular losses.

## Conditioning on the shorter members

[lagoon60.py](lagoon60.py) applies the following rule at h=k on branch one.

* With more than k shorter members use the alternatives for adjcost in [rods.md](../algebra/rods.md), with minimum-size list prices F at K=k. Apply the same shortgain where indicated there. No positive credit for extra rows is required.
* With at most k shorter members, take the usual shorter or partial-witness prices of delta90.py. To apply regular losses one can use the full credit gain(B)−k in the lower bound for the actual number of measured rows. This credit does not need to be the amount subtracted from each upper estimate. A putative failure implies the raw row count exceeds the original target plus this credit and the previous losses, independently of the method of bounding it above.
* With no shorter member and no partial witness, the third case of delta90.py measures only crooked rows of size at least k+1. The required number of these rows has credit gain(B) plus the net unused length-k allowance after paying for up to 1+k(k−1) members. Losses now begin at k+1.

Take the maximum over the alternatives. For each branch and each pass over the grids, writing q for the target, γ for its credit and T for the previous losses, the two required strict thresholds are q+γ+T and 2(q+γ+T)+1−W where W is the one-label allowance at the measured minimum.


## Counting central intervals with separate arm lengths

In [strand60.py](strand60.py), let A and T be lower bounds on the two ordinary arm lengths, including their common pivot. For nonnegative x<A and y<T the pivot interval extending x to the first side and y to the second is covered whenever

    (A−x)(T−y)>z.

This follows from its uncovered rectangle otherwise. Write a≤b for the sorted depths A−x,T−y. Every pair of positions within such an interval has a common ordinary union leaving at most o+u positions outside, where

    u=floor(z/a)                         if z≤a(b−a),
    u=a+b−ceil(2 sqrt(ab−z))            otherwise.

For positions on opposite sides this follows from the two-rectangle estimate in [veil.md](../algebra/veil.md) with separate depth bounds. For a same-side pair take the outermost position and use its missed degree ≤floor(z/a). Thus every pair in the interval has price at most exact(o+u,x+y) of [mosaic.py](../../independent/next279/vault/algebra/mosaic.py). If more than e different candidate intervals have this price at most Z, at least one is an actual member. Any smaller interval obtained by shrinking either extension also has price at most the same Z, since its pairs are a subset. This proves the staircase count in shape. The additional calculation with x=y=X.mid applies this argument directly to the square known to contain an actual interval. Use the better of these two prices.

## The second branch

For h=k and no pair overlapping in k−1 terms use delta90.py with the new central price and grid losses. If the paired case has no partial witness, charge the overlap-k−1 pair by the same rules, taking the earlier reduction n−k−1 both as credit and as saving.

When h>k with no paired overlap, price through c first with minimum K=k+1 and h partners. Off c use the two disjoint differences of k-members meeting only at c, so the other k−1 lists have k−1 partners at minimum K=h, with earlier exclusions beginning at one. Through c at threshold two, pay the clipped distance from a progression containing both c and the assigned partner, as in [bridge.md](../algebra/bridge.md). The minimum-size proof applies unchanged. Every progression involved in peeling contains both anchors, and the pure payments use a maximal anchored section. Thus the one-label deficit through c always has a core containing c. For rows off c use the ordinary clipped cost. Apply the single common supply of [tiny.md](../algebra/tiny.md) with the refinements of bow.md. Since the chosen labels are never c, each has an avoider of size at most k. The ordinary grid losses still use the unrestricted one-label bound W computed with h.

For the paired overlap with a partial witness, use the prices of delta88.py, with the following substitutions. At h=k take minimum K=k on all lists, since the charge includes the crooked k-members. At h>k take K=k on the list through c and K=h on the other lists. The weighted credits from including the crooked k-members are just those of delta88.py. For h>k the same common supply calculation applies to the remaining rows of size at least k+1. At h=k use the unrestricted supply at k+1. Apply the earlier central-order discount appropriate to each class as in bow.md. The minimum over possible placements of the discounted list is used even if other discounted lists are available.

[sand60.py](sand60.py) separates the h>k calculation with just one nonsingleton class from the case with at least two such classes. For the first case the cap b on all k-members is the larger of the two bounds in onestar and the union case of bow.md. The unused reserve n−b is then also available as credit in the grid-loss calculation. No such credit is used in the second case.

There is one additional one-label estimate in [band104.py](band104.py), at d=1 with exact arms and exterior count. If no_exterior holds at width L−1 there is no exterior label carrying three cores. Indeed the end of the first and the beginning of the last leave at least L−1 between them, and every ordinary interval has to meet both cores. No label in the common intersection carries three cores if o<3(L−2), by tiny.md. For an interior label outside the intersection, the first-to-third distance of starts is at least 2(L−1), and the missing end-column argument of bow.md gives the necessary test in repeat79.interior at w=2L−3 and span L−1. If none of the three kinds of labels can occur three times, the fee above the first two d=1 slots is zero.

## First branch at h>k

In [marsh70.py](marsh70.py) write R for F at minimum K=k, threshold t, and F for the list price at minimum K=h, threshold s, with 1≤t≤s≤2. Use R(h) through c. Every other counted row avoids c and thus has size at least h. First hits through c are always taken first. All lists off c have at most k−1 partners. A central pair occurs either on the initial list, or on a later list with l earlier exclusions and b partners where l+b≤k. Through c use its avoiding witness. Otherwise use the first central common hit after c, the first central hit of the first difference after the common points, or the corresponding order with the partial witness. The argument is precisely the one for delta89.py after excluding c. With the root price scaled by s and off-c prices by t, a uniform discount is the lesser of

    s max(0,R(h)−R(h−1)−Z)
    t max(0,min_{1≤b≤k−1}(F(b)−F(b−1)−(k−b))−Z).

For two witnesses with overlap j, sizes at most u,v≤k and c in the overlap, the remaining j−1 common hits have k−1 partners each. Their exclusions cost a reduction of (k−1) binom(j,2) in the unscaled off-c estimate. Use the smaller of the two orders on the differences as in [tight.md](../algebra/tight.md).

Every k-member contains c. If there are no shorter members in branch one, take a pair with j from 2 to k−2. Choose a shortest avoider of an overlap point other than c. It has size k and contains c. Thus a partial witness always exists. With b points in its overlap and m=k−j, the unscaled off-c price is

    (b−1)F(k−1)−(k−1)binom(b,2)
      +(j−b)F(k−b)−(k−b)(binom(j,2)−binom(b,2))
      +mF(m)−m²(m+2j−1)/2.

This follows by taking the hits other than c in the same order as in delta83.py. Use the full credit gain(B).

If at most k shorter members occur and all have size k−1, use the two-witness prices with sizes k−1,k for a single shorter member, or k−1,k−1 when there are at least two. In the latter case the two shorter members contain both distinguished points so j≥2. Deduct gains gain(B)−1 and gain(B)−k respectively and retain the smaller as credit.

For a member of size at most k−2 apply the usual two-witness price on sizes bounded by k−2,k. For more than k members of size k−1 with none shorter, apply the alternatives of adjcost from rods.md at the same prices. Either two have 2≤j≤k−3, or they extend one common P of length k−2. In the latter case any member of size at most k meets P since it cannot contain all distinct extension labels. Take an avoider of a point of P other than c to provide the partial witness. In the last display take j=k−2 and m=1, using two extension labels for rows avoiding P. If P misses the central interval then both extension labels are central. Use shortgain in these last two alternatives, as in adjcost. These alternatives and the k−2 case may use zero credit in the grid losses.

In all cases subtract each gain multiplied by st before division. For t=s=2 add twice the common one-label supply in the scaled numerator, using the anchored clipped cost through c as above. For t=1,s=2 add the one-label allowance at minimum h, since only rows off c incur a shortfall. This last rule is [mixed.md](../algebra/mixed.md). Use the best of the three threshold pairs for each group of alternatives, and use the unrestricted W at minimum k for regular losses.

## Distinguishing the common grid hits

[raft70.py](raft70.py) and [jet60.py](jet60.py) separate two possibilities for the common grid intersection on any regular step. They can be used through n=79. Let h>k. At a fixed threshold let F be the price at the measured minimum K, P the price at minimum max(K,h). Use the central pair price of [mosaic.py](../../independent/next279/vault/algebra/mosaic.py) in place of the coarser capray product in flank.md.

* If c is absent from the j-term intersection, every common-hit list has at most k partners. Its aggregate price before discounts is jF(k)−k binom(j,2). Each of the j central discounts uses F(k)−F(k−1) and its number of prior hits.
* If c belongs, take it first. Each later first hit x has an avoider of size at most k which contains c. Remove c from the partners, since all counted rows of this class avoid c. The class has minimum size max(K,h), and at most k−1 partners. Their earlier exclusions start at one. Thus use F(h)+(j−1)P(k−1)−(k−1) binom(j,2). Take the central discount at c alone, since the central partner on later lists could be c itself.

In the latter case the through-c price still pays the pair-specific clipped cost of bridge.md. For the grid-loss calculation let W be the one-label bound at the measured minimum and U the common one-label supply of tiny.md, where every chosen label is different from c. If t=2, the shortfall in this latter case can be bounded by min(W,U). All shortfalls through c have a core containing c and a partner, and all other shortfalls are on rows avoiding c with minimum size h. This permits adding max(0,W−U) to the savings against the original threshold in this case only. The code uses the smaller saving across the two cases. For h=k it uses the single ordinary formula of rows60.py, with the same change of central price and no shortening of the lists.

The calculation takes this refinement on branch one with h>k in raft70.py and also on branch two in jet60.py. If invoked with just the old threshold inputs, the revised grid routine uses the new list sizes alone and leaves the shortfall estimate unchanged.

## Packing five-term cores

[pontoon70.py](pontoon70.py) is an additional refinement of raft70.py on the first branch at k=6 and h>6, in the case without shorter members. Fix a six-element crooked row X admitting a progression of length five. It has a unique such core. Two distinct five-term progressions in X would intersect in at least four points. If their steps differ, at most three terms of the smaller-step progression can be on the other progression. At equal step they would have consecutive starts on one grid and their union would make X regular. All the six-element members contain c. We count specifically those crooked six-element members having a core through c, so as to cover the one-label deficits at c.

If any two six-element members overlap in three or four positions use their partial witness charge from marsh70.py. Otherwise intersections of distinct six-element members have sizes one, two or five. Consider only the five-term cores through c of the indicated crooked six-element members. Two distinct such cores meet in at most two positions. Indeed an overlap of at least three would force their associated rows to meet in five positions, and this five-term progression would be the unique core of each.

For each c, [pivot6.py](pivot6.py) gives an upper bound for such distinct cores. Translate c to zero. For step d the possible cores through zero have index starts −i with 0≤i≤4. Their starts must differ by at least three to have overlap at most two. Hence there are at most two starts at this step. Enumerate all feasible subsets, restricting to the actual board. Compare the options between consecutive steps in each chain d,2d,4d,... beginning at an odd d, requiring that no pair have three points in common. This is exactly the comparison of the bits at offsets 8+j and 8+2j in compatible. Optimize the number of cores along each chain by dynamic programming and sum the maxima. Other conflicts may be ignored. Take the maximum over c, using reflection. Denote the result by B.

A repeated core P has at least two different extensions, and is their intersection. If there are two distinct repeated cores P,Q, let j=|P∩Q| be one or two. For the rows meeting both use the ordinary two-witness calculation with u=v=5 and common c. For rows missing P add F(1)−5 for its two extension labels. Do likewise for Q. Here F is the off-c price at minimum h, with threshold two. These costs bound even rows missing both. The central pair discount is valid. If c is not central and both cores have central hits use the ordinary common or difference hits. If either core has no central hit, its two extension labels are both central. This and the overlap-three-or-four case above form the first alternative in class2.

If there is just one repeated core, take its partial witness charge with overlap five. There are at most B distinct cores through c and at most maxlabels(n,G) extensions of the repeated core. The latter follows exactly as for onestar in bow.md, counting only crooked extensions, which each have a distinct one-point label. Thus at most B+maxlabels(n,G)−1 six-element rows can incur a shortfall through c. Without any repeated core, use B alone and the original overlap-two charge. Such a pair exists by the branch definition in the absence of overlaps three and four.

In these last two alternatives take the common one-label supply on the remaining rows at minimum seven, adding the separate six-element allowance just proved. It is valid both in the threshold-two cost and on any regular grid whose common intersection contains c. The repeated-core alternatives are properties of the original family, independent of the assignment of partners. All uses retain the original grid calculation with unrestricted W when c does not belong to the common intersection. The regular losses start at length six, as no separate length-six regular allowance has been credited.

Example commands are

    python3 -I -B strand60.py 60 6 63
    python3 -I -B jet60.py 60 6 62
    python3 -I -B marsh70.py 75 6 71
    python3 -I -B pontoon70.py 71 6 71


## Common points and exterior positions

[harbor70.py](harbor70.py) bounds the outer rows separately for each of the two possibilities in raft70. When c belongs to the common intersection, the outer rows avoid c and therefore have size at least max(K,h). Use this minimum in the list charges of rows60. If c is absent keep minimum K. Here K refers only to counted crooked rows, independent of the minimum regular length L used for the grid losses. The depth bands of flank.pre depend solely on n,L,j,d and the trial loss m, so it suffices to check both alternatives in each band. The thresholds defeating them can differ.

[skiff70.py](skiff70.py) for branch one with h>k and [wake60.py](wake60.py) also on branch two use the following additional upper bound on the raw crooked row count at minimum K≥6. Charge the one-label rows by W. For fringe f≥2 use bow.total on rows inside J and farrows.charge on rows with one exterior position, as in [bow.md](bow.md). Write o for the number of exterior positions. For rows with at least two exterior positions use any order of those o points, assigning each row by the first two it hits. At a first hit with r later possibilities its charge at threshold two is at most F(r)−r(o−1−r), since o−1−r positions were excluded. Each row in question pays two, so sum the floors after halving these bounds for r=1,…,o−1. As in delta90, use each partner list in order of distance from its first hit. The choice of second hit can use this different order without affecting any of the prescribed earlier exclusions. The tests use at most 13 exterior points, hence at most 12 partners.

A credit γ that had already been deducted in computing net counts is deducted from this alternative raw bound too, before applying grid losses. This is valid because no regular allowance involved in those losses was used to pay for these crooked rows. On branch two use the anchored one-label discount in common classes through c only when h>k.

## Two exterior anchors

The two scripts [shell70.py](shell70.py) and [barge70.py](barge70.py) supply alternatives to the last count on boards n≤91. Fix a split of the exterior positions to the left and right of J. For each exterior pair x<y let p bound the number of rows with f≥2 through the pair. Use F(1) at threshold two divided by two, rounded down. If g=y−x has at most one prime divisor then all steps are comparable, so the peeling argument above gives floor((n−K+2)/2). Let q≤p bound the number of these rows whose only exterior points are x,y. The desired count is at most

    floor(Σ_(x,y) (p+2q)/3).

Indeed a row with exactly two exterior points is charged three times, and any other row under consideration is through at least three such pairs. Maximize over the split, allowing reflection of the whole calculation.

For q write each row as X={x,y}∪P with P contained in J and m=|P|≥4. Say a point of P is spanned if a progression contained in X contains that point and x,y. Otherwise it is private among all rows through x,y, by the intersection condition. Thus at most w=|J| private points occur over this class of rows. The principal bound for q will be floor((w+ℓ)/3), where ℓ pays the shortfall on rows with fewer than three private points.

### The case in which P is a progression

Suppose x<y are both on the left. The spanned points are the consecutive prefix y+g,…,y+ag in X. Indeed x and y must be consecutive in any spanning progression. At least two points are private since f≥2. If y+g lies strictly left of J, no point is spanned, giving q≤floor(w/4) even for nonprogressions. If only two points are private then y+g,y+2g lie in P. The step d of P divides g and g/d≥2 since otherwise X is a progression. At most ceil(m/2) points of P are spanned, so m≤5. For m=4 the ratio g/d can be 2 or 3 and for m=5 it can only be 2. The private position y+g+d is then fixed by the ratio. There is at most one such row for each ratio, so charge [2 divides g]+[3 divides g]. Reflect for x,y on the right.

With x,y on opposite sides and at most two private points there are at least two spanned ones. One is not the midpoint. A progression witnessing this spans the whole gap with at least two consecutive interior terms. Thus its step is divisible by the step d of P, and X in units of d consists of endpoints 0,v and the positions s,…,v−t, where v=g/d and s,t≥2 by f≥2. Position i is spanned exactly when gcd(i,v)≥max(s,t). Indeed this gcd is the largest possible step for a spanning progression, and it works precisely if both ends reach P. The short loop exceptions checks 5≤v≤91, m=v−s−t+1≥4. Exactly the following choices have at most two private points, and each has two.

    (8,2,2) (9,3,3) (10,2,2) (12,2,2) (12,3,3) (12,4,4)

The choices for v=12 are nested and two cannot coexist since the smaller row is crooked. Thus add one for each v among 8,9,10,12 dividing g.

### Nonprogressions in shell70

Any three consecutive points u<v<r of P with unequal gaps must have u and r uncovered by ordinary members, or their intersection with X would have the same unequal consecutive gaps. Such an edge crosses the pivot strictly. Put α=u−min(J)+1 and β=max(J)−r+1. Then α≤A−1, β≤T−1 and αβ≤z by the uncovered rectangle. In particular r−u=w+1−α−β≥w−z.

Here shell70 assumes w−z>2(o+z−1). For both exterior points on the left, r is private, since otherwise the two terms r−g,r−2g would lie strictly between u and r. Thus there are at most z such nonprogressions for this pair and each needs at most one unit. On opposite sides u and r are both private, since a progression spanning u has step at most u−x≤o+z−1, requiring two extra points before r. The same holds for r by reflection. Again z units suffice.

### Nonprogressions in barge70

Suppose x<y are on the left. Put r₀=min(J)−y. When g<r₀ no point is spanned. Otherwise require w−z>2g and A>q₀+g, T>q₀, where q₀=X.mid is the radius guaranteeing an actual central interval. As above, consider only rows with exactly two private points. There are at least two consecutive spanned points y+g,y+2g. If a private point comes before or between these, then the portion of P up to y+2g is a progression, since no broken consecutive triple fits into span 2g. It contains three or four points after y including the two spanned ones. Its step is g/2 or g/3 with the same private positions as before. A first interleaving point later in the spanned prefix would give a broken triple with the preceding two consecutive prefix terms, also impossible.

The remaining case has a spanned prefix ending at v followed by two private points r<t. Then v−g,v,r form a broken triple. If v lies strictly before the pivot minus q₀, the guaranteed central interval must be hit at r or t, so the pivot is strictly below r and r is at most q₀ to its right. Also (g−r₀+1)(T−q₀)≤z. At most q₀ such rows are possible by privacy of r. Otherwise α≥A−q₀−g, so r,t both lie within the last floor(z/(A−q₀−g)) positions, giving at most floor(z/(2(A−q₀−g))) rows. Use the total of these allowances with the interleaving-point bound for *all* P including progressions, and reflect for right pairs.

For opposite anchors choose terminal lengths a,b so every uncovered edge meets the first a or last b positions. Given a, take b=min(T−1,floor(z/(a+1))) unless a=A−1, when b=0 works. Require, with l=min(J)−x, that for every 1≤α≤a,

    w+1−α−min(T−1,floor(z/α)) > 2(l+α−1).

Then the first endpoint of a broken triple in this terminal segment must be private by the two-step argument of shell70. Impose the reflected test for b. Thus at most a+b nonprogressions occur, each with at least one private point. If no admissible choice is found use p alone.

An extra unit for each row with only one private point is needed. For such a row consider the orders of the progressions in X between x,y. These are the numbers of gaps, all dividing g, and they form a divisor ideal. Their least common multiple M cannot itself occur, since otherwise all spanned positions together with x,y would form one progression, contrary to f≥2. Choose a minimal absent divisor λ of M under divisibility. It has at least two prime divisors since each prime power dividing M occurs. Every proper divisor of λ occurs. Two rows choosing the same λ have intersection a progression through the anchors containing all these proper-divisor progressions. Its order is divisible by their least common multiple λ, a contradiction. Charge once per divisor of g having at least two prime divisors. This proves the nonpure term, added to a+b and the progression exceptions.

## Distinct partners on disjoint petals

[petal70.py](petal70.py) treats branch two when h>k and every two k-members meet at c alone. Write these members as {c}∪Dᵢ, i=1,…,m, with j=k−1 positions in each petal Dᵢ. We have 2≤m≤min(h,floor((n−1)/j)), since an h-member missing c meets all petals. The difference between this last bound and m is additional credit in the budget.

For a fixed i≥2 use the unpaid bound of sand60 with D₁ as the first off-c list and Dᵢ the second. If c lies outside the chosen central interval then fix a particular hit of D₁ in the interval and order it first. Retain the corresponding list unaltered including any central discount. If c lies inside, the central discount is through c and again we may set aside one list of D₁. For each of the other j−1 choices x in D₁ the usual price F(j) is reduced by the earlier exclusions. Before those exclusions the minimum-size base amount is

    b=j(n−h+t)−binom(j,2).

The unpruned chainpair computation [pilothits.py](pilothits.py) gives excess over base at most v(g) on a single partner of gap g, taking the maximum at that gap with zero included. Its mask contains g as its largest step. Across all m−1 choices of Dᵢ the j(m−1) partners are distinct. Hence their total excess for a given x is at most H, the maximum over possible x of the sum of the j(m−1) largest v(|y−x|) over all other positions y. Averaging over i gives a saving for at least one choice of i of at least

    max(0,ceil((j−1)((m−1)(F(j)−b)−H)/(m−1))).

Earlier exclusions are the same for every i. Choose i separately at thresholds one and two if needed. The same one-label allowance applies, since it only requires c in the core of each one-label row through c. For any group of values of m take the largest upper net count and smallest guaranteed credit when applying the conditional grid losses.

Example replay commands are

    python3 -I -B barge70.py 70 6 101
    python3 -I -B petal70.py 71 6 102

## Using the minimum off-c size on exterior pairs

[dock70.py](dock70.py) is an additional two-anchor calculation for h≥8 and counted crooked rows of size at least six. If z=0, J is an ordinary member and the intersection of every crooked row with J is a progression. More generally, if

    min(A,T)−q₀≥2z,

every such intersection with at least four positions is a progression. To see this, take a broken consecutive triple. Its endpoints are within z positions of the respective ends, so the middle point must hit the guaranteed central interval. In a triple consisting of a predecessor and the first two points, the gaps must be equal because the middle point of the original triple is not in the last z positions. But its distance to the first point is at least z, while a predecessor is less than z positions from that first point. Similarly there is no successor. This proves the assertion, and in particular f≥2 now requires at least two exterior positions.

Use the same sums of p+2q at K=6, maximizing also over the position of c. We may use the plain progression bound on q from shell70. In addition charge h−3 private points per row with exactly two exterior anchors. Call a row long if m=|P|≥h−2 and short otherwise. A long row with at most one spanned point has no deficit. For the remaining long rows the following charges suffice.

* On the same side, a ratio l=g/d≥2 permits at most one row because of the fixed private point y+g+d, with the notation for left-hand anchors above. Its private count is at least m−ceil(m/l), so its deficit is at most floor((h−3)/l). Add this for each possible divisor l≥2 of g.
* On opposite sides at least two spanned points again force the form 0,s,…,v−t,v. Enumerate v dividing g and all s,t≥2 with m=v−s−t+1≥h−2. Sum the positive parts of h−3 minus the actual private count from the gcd test. This can overcount incompatible rows.

Every short row contains c. If c is exterior and not an anchor there are none. If c is one of the anchors keep the plain bound only. For c in J at most one short row has c private, giving extra deficit at most h−5 since every progression case has at least two private points. On the same side c cannot be spanned unless its distance from the nearer anchor is divisible by g. At distance exactly g keep the plain bound. At any larger multiple every short row with c spanned has at least two spanned points. Instead of the long charges allow h−5 per ratio l for all rows with at least two spanned points and h−5 for a short row with c private. On opposite sides with gcd(g,c−x)=1 no row spans c because a spanning progression would be the full interval and make X regular. Otherwise use the plain bound. This proves longbase.

## The board span in partner lists

[ferry70.py](ferry70.py) sharpens the list charges in the witness and conditional grid bounds. Use the unpruned positive fees and their step sets in [fullhits.py](fullhits.py), which matches chainpair up to the insertion of a positive fee. The largest step in each set is the actual gap g of that partner. As in chainpair, the step sets for a single list on one side are pairwise disjoint. Enumerate their disjoint subcollections, retaining the largest total fee for each set of partner gaps. If the first hit is at position x starting from zero, the left gaps are at most x and the right gaps at most n−1−x. Maximize the two side totals with their combined partner count at most r and over all x. Add this excess to r(n−K+t)−binom(r,2), taking the better of this and the preceding list price F(r). The monotonicity test on the list increments for padding is retained. Both common-list prices and their corresponding conditional deductions use the same refined prices.

For m−1 remaining petals form m−1 such single-list choices on each side, each with at most j positive gaps. Different petals can reuse steps, but their gap sets on a given side are disjoint. The recurrence in links retains the maximum sum for each union of disjoint gap sets, then maximizes over x with the same span requirements. It may allow j hits on each side of each list, which only increases the bound. Use this sum for H in the preceding averaging proof.

    python3 -I -B ferry70.py 71 6 101

## Placing the root on short grids

[shore70.py](shore70.py) uses [band105.py](band105.py) with the mixed one-label supply at threshold two. Here L is a minimum *core* length. No chosen label equals c, since through c the charged progression always contains c. On each step d with b=1+floor((n−1)/d)<h−1, all such progressions contain c. At exact arm lengths A,T and exterior count o, enumerate all splits a,o−a and the actual position c. A reflection covers the other orientation of the arms. For each d use [rootmasks.py](rootmasks.py) to determine an upper bound on the number of first-slot labels for that simultaneous placement.

Enumerate all candidate core lengths at least L, and all starts on the board. Use the mask candidate from [phaseband4.py](phaseband4.py) as proved in [delta.md](delta.md), taking the whole core as its window. Here the start relative to J is the actual start minus a. Convert its exterior bit to the actual exterior positions. Remove the terms of the core and the two positions that would make the row an ordinary extension on that same progression. For each c, the union over cores through c gives the required first-slot bound. The original calculation for these d has no additional fee or independently assigned slot cut. A first slot matched by a discount may be improved separately beyond the value of that whole discount. Concretely take the positive part of its old capacity minus any such discount minus the new mask bound. This is valid since restoring the whole discount suffices to replace the first-slot bound at either end of a match. Sum these savings at a fixed placement then take the minimum over placements.

## Regular losses on the actual residue of c

[jetty70.py](jetty70.py) keeps L for the minimum *regular* length measured in the loss calculation. Let M(g,L) be the sum of min(s,g+1−s) over L≤s≤g. At a step d the original regular allowance is M(g,L), with g=1+floor((n−1)/d). Assume h>L. If there are no regular members of that step and lengths L,…,h−1, at least M(g,L)−M(g,h) is lost.

Otherwise one of them contains c and the entire regular step family is on c's residue, by intersection. Put u=floor(c/d), v=floor((n−1−c)/d) in zero-based coordinates and b=1+u+v. All its members of length s<h contain c, allowing at most

    max(0,min(u,s−1)−max(0,s−1−v)+1)

of that length. For the rest use M(b,h). Deduct this total allowance from M(g,L). If b<g, then b=floor(n/d). For b≥L the earlier conditional step loss may instead be computed on this shorter grid and added to M(g,L)−M(b,L). This is bound in jetty70. The proof of [cavity.md](../algebra/cavity.md) and the depth bands of flank apply verbatim, with b as the actual grid size in the erosion and center-depth computations, n still the board size and floor(n/d) still an available lower bound on grid size. Keeping extra impossible outer pairs in a list only raises its nonnegative upper allowance.

Use the weaker lower loss of the two cases, and take the maximum with the original unconditional step loss. Sum over steps at a fixed c before taking the minimum over c, with one orientation by reflection. These are valid lower bounds at each iteration of the conditional step calculation. If an iteration stops improving the known loss one retains the preceding bound.

## A single repeated progression of length five

In [mooring70.py](mooring70.py) the repeated-core case in pontoon70 can use a smaller bound on the number of one-label extensions of the one repeated progression. At exact ordinary parameters enumerate all five-term progression steps and starts relative to J. A start may be as early as −o, or as late as n−1−4d. Use the same candidate mask as in shore70. Remove all core terms and adjacent extending positions inside J. If exterior labels are possible allow o minus the number of core points already exterior. The maximum over the cores bounds the number of crooked extensions of the repeated core, without combining the possible labels for different cores.

## Repetitions in the mixed supply

[cutter70.py](cutter70.py) uses [band106.py](band106.py) and [twofilters.py](twofilters.py) in the following range of steps d≥2, writing L again for the minimum core length.

    h−1 ≤ b ≤ 2L,      b < h+L−3.

A fixed label with two occurrences on the same core residue has intersecting cores in at most two terms. Two common terms must bracket the label at their midpoint. This is the overlap lemma of [tiny.md](../algebra/tiny.md). Neither core can have length at least h−1, since their union would have length at least h+L−3. Thus both contain c, on its residue R. Three occurrences are impossible because the first and third cores of a fixed label in start order would be disjoint.

Use the same placement enumeration as in shore70. For each core residue union the permitted label masks for the long cores on it. On R include also the short cores through c. Exclude c from the resulting union. This bounds the first slot, and the masks on each residue bound the singleton-residue alternative. There are two types of repeated labels, all repeated pairs being on R only.

* With just one common term the two short intervals meet at c, so one ends there and one starts there. Intersect the corresponding two unions of masks. No such label is on R. Indeed the two intervals occupy at least 2L−1 consecutive terms of R, leaving at most one adjacent term there, forbidden as it makes one row regular.
* With two common terms the label is c+d/2 or c−d/2. Test the two possible endpoint pairs in the same way using intervals starting and ending at the two common terms.

Let q count the first mask, u the largest count in it on any one residue, and v the number of midpoint possibilities. Let r count the potentially occupied core residues. For each label with a repeated pair retain that pair for the two slot bounds. Hence all same-residue repetitions are bounded by the second slot and by q+v. Any further copies come from distinct core residues, regardless of this choice of retained pairs.

For a single occupied core residue there is no further charge. For two occupied core residues, if neither is R there are no same-residue repetitions. If R is one of them, write S for the other. Every non-midpoint repeated label must belong to each row on S, since the row has to intersect both cores with their label and cannot contain c. Thus at most u+1 non-midpoint labels repeat, of which at most u are on S. With a common residue R or S, either every R-core row has its label on S or every S-core row has its label on R. In the first situation all repeated labels are on S. In the second all non-midpoint repeated labels are on S since they cannot be on R. There are at most two cross-residue copies by the two-residue argument of tiny.md. If the common residue differs from both core residues, all rows have one common label and there is at most one extra copy. In a triangle without a common residue there can be just one duplicated label, necessarily on the third residue and common to all rows using that third residue. Thus in the two-core-residue case, beyond the first slot the charge

    2 + min(second slot, u+v)

suffices. Indeed allowing one fewer duplicated label pays for the possible extra non-midpoint repeated label also when the second slot is the smaller bound.

With at least three occupied core residues in a triangle allow three duplicated labels as in tiny.md. Two rows on distinct core residues other than R can have at most two common terms, so at most two non-midpoint labels repeat. The additional bound beyond the first slot is

    3 + min(second slot, 2+v).

With a common residue and at least three occupied core residues the rows on all other core residues share a single label on the common residue. If R is the hub, no non-midpoint repeated label can occur, since it would be in all leaf rows and hence on R. If R is a leaf there is at most one repeated label. The number of cross-residue copies is at most min(H,r−1), where H bounds the shortest avoider of each label, by the same leaf argument of tiny.md. This gives

    min(H,r−1) + min(second slot, max(1,v)).

If the hub itself is unoccupied there are r leaves but at most r−1 cross-residue copies. The same bound holds if R is unoccupied.

Take the maximum over these alternatives. Any saving beyond the previous bound on this step is used only after restoring the entire discount of every matching edge incident at either slot. This leaves the rest of the matching valid, even when both ends of one edge receive improvements. As in shore70 take the least total saving over the possible common placements.

    python3 -I -B cutter70.py 71 6 101

## Unequal consecutive gaps near the ends

[channel70.py](channel70.py) and [channel71.py](channel71.py) extend dock70 when z is positive. The count under consideration has K≥6 and 8≤h≤10. Let a=min(A,T)−q₀, where the chosen actual central interval is in the square of radius q₀. Assume a≥2 and set r=floor(a/2)+1. Any row with at least four positions in J whose intersection there is not an arithmetic progression has a broken consecutive triple for which one endpoint has depth at least r from its end of J.

Suppose instead that all broken triples have both endpoints at depths less than r. As the middle point between two consecutive gaps must hit the central interval in this case, it has depth at least a≥2r−2 on each side. If a predecessor is present, that predecessor, the first endpoint and the middle point have equal consecutive gaps. Otherwise their last endpoint would have depth at least r in a broken triple. But the distance to that middle point is at least r−1 while the gap from the predecessor is at most r−2. The same contradiction results from a successor. This proves the assertion.

In channel71 increase r when 2r−2≤min(A,T) and

    min((A−2r+3)(T−r+1),(T−2r+3)(A−r+1)) > e+z.

Indeed under the contrary assumption, if the middle term of any broken triple had depth at most 2r−3 on the left, the gap to its right endpoint would force at least (A−2r+3)(T−r+1) absent ordinary intervals. Each starts after the middle term and ends before that right endpoint. Use the reflected calculation for small depth on the right. The middle term therefore has both depths at least 2r−2, which is all the preceding argument needs.

Put t=floor(z/r). Require t<r and w−z>2(o+t−1). For each such nonprogression choose a broken triple with one endpoint of depth at least r. The other endpoint is in a terminal strip of at most t positions. Let i,j be the maximum depths of the chosen terminal endpoints on the left and right respectively, using zero for an empty strip. Since their uncovered rectangles include rectangles of widths i and j with opposite depth r, one has

    r(i+j)−ij ≤ z.

Maximize over these possible widths. Enlarging either strip preserves the covering claim, so only coordinatewise maximal choices are required. Reflection interchanges i and j. The remaining bounds depend symmetrically on A,T and maximize over all exterior splits.

For exactly two exterior anchors on opposite sides, the chosen terminal endpoint is private. A progression spanning that endpoint would have step at most o+t−1, leaving two extra points strictly inside the broken triple. For both anchors on the left, an endpoint in the right strip is private by the same argument. The left strip is also private unless it contains y+g, since the spanned prefix starts there. For this exception use the unrestricted pair bound p, improved if possible by the same-side calculation of barge70 with each arm depth minus q₀ bounded below by a. For y+g still before J no point is spanned. Use reflection for both anchors on the right.

Thus outside the exceptional pairs there are at most i+j nonprogressions, each with at least one private point, or at least two on the same side by the single-prefix argument. To the deficits of dock70 at a rate b of three or h−3 private points per progression add (i+j)(b−1) on opposite sides or (i+j)(b−2) on the same side. Maximize over c and the exterior split as before, and retain the old bow and farrows counts for zero or one exterior point.

## The largest pencil of shortest rows

[sloop60.py](sloop60.py) applies at h=k on branch two with no pair of k-members intersecting in k−1 terms. The k-members form a family of m blocks of size k with all intersections of size one. Choose a point x with the largest block degree d. One has 2≤d≤k since there is a block missing x and it hits every one of the d disjoint petals. Counting all other blocks through each point of one block gives m≤1+k(d−1). Against the earlier reserve 1+k(k−1) this gives credit k(k−d).

Use the same petal procedure as in ferry70, with the through-x list of k partners supplied by an avoiding block. The other lists each have k−1 partners. All measured rows have minimum K=k+1 and the one-label bound is the unrestricted one. If x lies in the chosen central interval use a central partner on the first list. Otherwise each of the d petals hits that interval. Choose the first petal's central hit first and reserve its list for the central discount with one prior exclusion, exactly as in petal70. The other k−2 lists receive the savings from the d−1 choices of the next petal.

This script also uses the ferry70 list span in delta90.tariff and lagoon60.short. In lagoon60.pay it enables the same alternative barge70 bound when K≥6. The raw count in each alternative has the credit stated above in the section on shorter members.

## A partial plane on the six-member branch

[plane60.py](plane60.py) specializes this calculation to k=h=6 on the same branch. If m≤25, take at least six units of unused reserve in the pencil bound. Otherwise the maximum degree is six. The six lines through a point of that degree have a union S of 31 points. Every other line meets their six petals in six distinct positions, so all lines lie in S.

Write δ=31−m≤5 and let dₓ be the line degree on S and bₓ=6−dₓ. Counting incidences and pairs of intersecting lines gives

    Σ bₓ=6δ,       Σ bₓ(bₓ−1)=δ(δ−1).

Thus if δ>0 some point x has bₓ=1. The five lines through x cover 26 points. Add the line consisting of x and the five remaining points. It meets each old line through x just at x, and every other old line at its unique point outside the five original lines through x. All degrees are still at most six since at a point the lines otherwise use more than 30 distinct other positions. Iterate to get 31 lines. Each point now has degree six and each pair of points occurs on exactly one line, by counting the 465 pairs. No uniqueness or classification of finite planes is needed.

Every counted crooked row X of size at least seven has T=X∩S meeting all m actual lines. Five or fewer points meet at most 1+5·5=26 lines, since after the first point every further point adds at most five. For m=26 equality with five is possible; it requires all five points collinear. Indeed two noncollinear additions relative to the first pair already lose an extra line. These five would miss precisely the other five lines through the omitted point of that six-point line. This boundary case is treated separately as described below.

For a six-point T let r be its maximum collinearity. For r=2 the number of lines met is 36−15=21. For r≥3 the r points on a line meet 1+5r lines, and each other point adds at most 6−r more. Hence r=3,4 permit at most 25 lines. Thus T must be a line or five points of a line plus a point outside it. In this last case write T=(L minus x)∪{y}. The four lines through x other than L and the line through x,y are all missing. As δ≤5 there is at most one such x, since two sets of four would need at least seven distinct missing lines. With δ=4 there are at most two choices of L and with δ=5 at most six.

The quantitative calculation is based on the sum of clipped costs through all pairs in S. On a pair of gap g the cost is at most n−5+v(g), using the unpruned fee of pilothits at K=7,t=2. At each gap there are at most min(30,n−g) pairs of S, since these edges form a forest. A row with at least seven points in S has at least 21 charges of its clipped cost. A row meeting S in a line has 15. Such a line, if present among the original six-members, is regular by its intersection with X. At step d there is at most one such line, with a second allowed only if 10d<n since they must have exactly one common position. Include also the δ missing lines. Per line, the rows with this trace have 25 excluded positions in S. One anchored pair therefore has cost at most n−30+max v. The same clipped argument works with these exclusions, retaining n as the upper board dimension in the fee calculation.

The step-by-step regular-line allowance always has at least one unused unit. If both step-one lines are present, after translation they are [0,5] and [5,10]. A step-two line cannot meet each in exactly one position. If it contains 5, a neighbor of 5 at distance two also lies in their union. Otherwise it must cross between the intervals via 4 and 6, so also contain 2 or 8. Consequently either the step-one allowance or the step-two allowance is not attained.

For each possible L in the five-plus-one case, bound all rows containing L minus x together by n−5+max v via any pair there. The bound is multiplied by six in the incidence calculation, since the shortfall of a six-trace is 21−15. This includes a possible trace of size five as well. Indeed such a trace requires δ=5 and all missing lines through x, so its L is included among the six choices already allowed. That x is the same unique possible center, and L is now the unique remaining line through x. The exact five-trace leaves 26 excluded positions, so its cost is at most n−31+max v. It needs five further units per clipped cost beyond the six already charged. These fit inside the spare 6(n−30+max v) from the unused regular-line allowance. Thus the calculation in plane, including at m=26, bounds 21 times the total clipped cost. Combine this with the one-label allowance and the conditional grid losses as before. The m≤25 calculation has credit at least six, and m≥26 has credit δ.

## The paired branch without a partial witness

[spar60.py](spar60.py) uses this further improvement at h=k when two k-members intersect in k−1 points. In the no-partial case of bow.md there is a core P with q extensions, 2≤q≤k, and a single other k-member Y avoiding P and containing all q labels. The unused credit is n−q−1. Through P use the j=k−1 lists of k partners from Y with minimum size k+1. On the rows missing P take two of the q labels as anchors, since all such rows contain every label. There are j prior exclusions.

The function minimax translates the smallest of q distinct points to zero. For each positive threshold on v(g) it checks whether the graph joining positions at gaps of at least this fee has a clique of size q containing zero. The recursive step fixes the least possible next point and restricts the rest to its larger neighbors, then tries the other candidates. Thus some pair among the q labels has fee at most the returned number. This improves the single-partner charge F(1) by using the smaller of this price and n−k−1+t plus that fee.

When P meets the chosen central interval, take a central point first with an available central partner from Y. In addition to the preceding pair improvement this saves at least the positive part of F(k)−F(k−1)−Z. If P misses that interval, all q labels hit it. In the missing-P class the pair price is therefore at most Z, giving a saving of at least the positive part of F(1)−j−Z. Use the lesser of the two savings, and minimize over thresholds separately at each q. The partial-witness case retains its previous bound.

    python3 -I -B plane60.py 60 6 62
    python3 -I -B spar60.py 61 6 63

## Ordinary charges on all positions of a root list

[chisel70.py](chisel70.py) is a further test at fixed ordinary parameters for h>k, using [stem.py](stem.py). Let K be the minimum size used to price the list through c. Fix the placement of c and of J. For each possible partner in J, when c is also in J, obtain the two-point charge from the ordinary intervals. For positions on opposite arms use the separate-depth formula in strand60 with the actual gap as the radius. For a same-side pair use o+floor(z/u) with u the depth of the outermost position on that arm, again with the actual gap. This follows by taking the union of intervals reaching that outermost position. Use no discount when either position lies outside J.

At threshold t call a partner cheap when its charge is at most n−K+t−h+1. For a list of j positions with j=h or h−1, place the other partners first, ordered by distance. For r such partners use the base r(n−K+t)−binom(r,2) and the board-span calculation of ferry70 restricted to the gaps of the noncheap partners, on each side separately. Then add the j−r largest cheap charges. It suffices to take r as large as possible, since adding a noncheap position to this upper estimate raises the base by at least the largest cheap charge and cannot lower the upper fee. The subset of available gaps used for the maximum always allows every possible noncheap position. In particular, no choice of omitted central partner when j=h−1 can increase this estimate.

Express the improvement as a nonnegative deduction from the prior F(j). Use the lesser deduction for j=h−1,h, and minimize also over the exterior split and both orientations at a fixed nearest-boundary distance of c. The original through-c central discount could either leave all h partners or handle one central partner independently with h−1 left. Thus the new deduction is valid in addition to this discount in both situations, as well as in the case where the central discount applies to a list avoiding c.

Apply the deduction before division at each threshold. On the mixed t=1,s=2 calculation its coefficient is two in the numerator, since the through-c term has weight one rather than one-half. On the paired branch where the shorter crooked members are included in the weighted count, use K=k on this list. In the unpaired case of branch two use K=k+1. For the conditional grid losses keep the possible distances of c separately as in jetty70. A failed family at a given distance must exceed the current net goal plus its credit and the previously proved total loss. Take the minimum such loss among the distances still possible for the next iteration. Distances excluded by the preceding unconditional bounds need not be retained. The code may retain some anyway, which only decreases this lower bound. A successful test excludes every distance simultaneously.

    python3 -I -B chisel70.py 71 6 101

## Six-member refinements at the two boundary degrees

[chart60.py](chart60.py) has an alternative calculation on the same branch as plane60. At steps one and two combined at most two regular six-lines occur. The argument above rules out the simultaneous presence of two step-one lines and one step-two line. If there are two step-two lines, translate their common point to zero. An ordinary six-line meeting each must contain zero since their remaining points are on opposite sides. It must then contain at least one of −2 and 2, giving two common terms with one line. Thus the step-by-step allowance can be reduced by two for n≥60. In panels the five additional charges of a possible five-trace are included explicitly at δ=5.

Here is the boundary case d=5 and m=25, with d the maximum degree in the linear family. Every point on a line has degree five by equality in the bound m≤1+6(d−1). Their union S has 30 points. Each point x shares a line with 25 distinct other points. For two points x,y sharing no line, the 25 intersections of a line through x with a line through y are distinct. They are exactly the neighbors of x and also of y. Consequently equality or failure to share a line is an equivalence relation, partitioning S into six groups of size five. Every line has one point from each group.

For every counted row X let T=X∩S. It must hit all 25 lines, so |T|≥5. Equality requires five points sharing no line, hence a whole group. With |T|=6, if T takes between two and four points of a group, a missing point of that group has five lines through it requiring five distinct hits outside the group. This is impossible. Thus T either contains a whole group or has one point in each. In the latter case fix a point x in T. The five lines through x are hit, and each remaining point in T gives exactly four further hits, with no overlap allowed. It follows that each pair of the remaining points must share a line through x. All of T lies on that one line.

Sum the pair incidence charges as in plane60, now using 435 pairs with at most min(29,n−g) of each gap g. A row with a whole group in T can be at most 11 charges short, and the total clipped cost through any fixed group is at most n−5+max v by any pair of that group. A line trace needs at most six additional charges. It is regular and has 24 excluded positions, giving at most n−29+max v through a pair there. This proves affine. When d=5 and m≤24 the unused reserve is at least seven. For d=6 and m≤25 it is at least six.

## A common k-term progression on the other branch

In chart60, dense applies to the final value q=k of spar60. All rows avoiding P must contain Y itself, so they do not exist unless Y is a progression. Let Y have step d. Use any adjacent pair in Y as the anchors, with j prior exclusions. For every i=1,…,k−1 there also exists an available pair of anchors at distance id. Thus the additive fee over the base n−j−k−1+t is at most the minimum of v(id) over these i.

Use the private-point reduction of [small119.md](small119.md) on the adjacent pair. If all steps of residual intersections form a divisibility chain it reduces to one row, at zero extra fee by the same chain argument. Otherwise two of the residual intersections through Y have incomparable steps d/r and d/s. Within the span of Y their union has at least

    1+(k−1)(r+s−gcd(r,s)) ≥ 1+4(k−1)

points, since incomparable positive integers after division by their gcd have sum at least five. These positions cannot have been used by an earlier private payment. The residual gross clipped charges have the same bound as in filterpair, namely t times the nonpure allowance plus the sum of ray capacities times the maximum pairwise coprime widths. Take all admissible orders without removing any by occupancy. If the resulting gross bound is raw and the displayed lower bound on occupied positions is S, the total is at most n−j−S+raw, giving the nonnegative extra fee max(0,raw+k+1−t−S). Minimize with the preceding fee and maximize over d.

## Reusing the alternative petals at each first position

[compass60.py](compass60.py) refines sloop60 and petal70 at fixed ordinary parameters. Use d for the number of petals in the chosen pencil and j=k−1 for their size. The off-center minimum K is k+1 when h=k and h otherwise. Through the pencil center retain the old charge. For **each** possible first petal D reserve one of its positions for the possible central discount as in petal70. At any of the other j−1 positions x, all remaining rows with first hit x must hit each of the other d−1 petals. One can therefore choose a different second petal separately for each x, without changing any of the exclusions from the first petal.

Before these exclusions the single partner-list price is b+E, for

    b=j(n−K+t)−binom(j,2).

There are at most j prior exclusions and at most j−1 further ones from earlier partners. In each list order the noncheap partners by distance first, calling a partner cheap when its ordinary pair bound of stem is at most n−K+t−2j+1. Thus every cheap partner can be paid within the corresponding base term, even with all exclusions. No positive fee is needed for it. For a given x use the lesser H(x) of the links bound from ferry70 and the sum of v(|x−y|) over all noncheap partners y on the board. Indeed all the partner positions are distinct across the other petals. In the latter sum maximize the exterior contributions over the split into two end segments, allowing all gaps within the board when x itself is exterior. The cheapest of the d−1 lists saves at least

    max(0,E−floor(H(x)/(d−1))).

The d(j−1) positions under consideration across all first petals are distinct. Sum the smallest d(j−1) of these savings over the board, and divide by d rounding up. This is guaranteed for some first petal, in addition to the central discount. The two thresholds may make different choices. At h>k the first position of the through-c list is still c, so the same root discount and one-label estimate of chisel70 apply.

## Position costs on the repeated progression

[ridge60.py](ridge60.py) uses the ordinary pair estimates of stem in spar60 when the no-partial alternative holds. All j=k−1 positions of P are first hits in their own lists. Each list has k partners or k−1 after the possible separate central pair. At least one such list may take a central pair if P meets the selected interval, as in spar60. Let K=k+1. Now there are at most j−1 prior exclusions, and at most k−1 further ones from earlier partners. The corresponding threshold for a cheap position is n−K+t−j−k+2.

For a fixed position x of P relative to J take the upper fee from ferry70 on gaps that are not cheap, with at most k partners. Allow every available gap within the board for exterior x. Maximize this upper fee over the possible exterior splits. The minimum of F(r)−r(n−K+t)+binom(r,2) over r=k−1,k, less this fee, gives a valid additional saving at x whenever positive. It is valid also when one partner has been removed and paid separately. Sum the savings on the j terms of P and minimize over all placements and steps of that progression. The enlarged board with o positions appended at **each** end of J is sufficient for this minimization. The remaining charge on the class avoiding P and the credit n−q−1 are unchanged.

    python3 -I -B compass60.py 63 6 62
    python3 -I -B ridge60.py 61 6 63

## Distinct first positions in the off-c estimates

[vane70.py](vane70.py) treats the first branch at h>k. Use the same split into alternatives and the same central partner as in marsh70 and pontoon70. Use the positional savings of stem on the through-c list. For the other lists let t denote their own threshold, which may be different from the one through c. The minimum measured size is h. The list sizes are at most k−1 and there are at most k−1 earlier first hits, so it suffices to call a partner cheap at price n−h+t−2k+3. As before, noncheap partners are assigned first in order of distance.

Let E(r)=F(r)−r(n−h+t)+binom(r,2). For each possible first position x relative to J compute a maximum fee U(x) on the noncheap partner gaps, allowing k−1 partners. It is enough to use gaps g with v(g)>0, since the other terms have no positive excess. Maximize over the possible board placements. Each list of r partners rooted at x has an extra saving at least

    max(0,min(E(r),E(r−1))−U(x)).

Indeed, removal of an independently paid central partner can leave r−1 terms. This argument works when r=1 as well, since E(0)=0. If shorter witnesses are padded, use extra distinct positions after the actual first hits. The added classes can be taken empty. One can likewise append unused partners to a hitting list, keeping that list disjoint from the previous first hits. An added partner or empty row class always has a nonnegative remaining base cost. The central discount is taken on the actual central hit.

The first positions in the list calculations for two witnesses or for a partial witness are distinct, since they consist of common hits followed by the first difference. Thus take the largest values of U(x), one per list. Match these in decreasing order with the values min(E(r),E(r−1)) in decreasing order. This minimizes the sum of the savings by a pairwise exchange, since the increment of max(0,a−u) in a is nonincreasing in u. Ties of entire saving vectors can be put in either order. In double retain this extra saving only on the rows hitting both cores, omitting the two additional charges for rows missing a core. The remaining formulas and projection onto the distance of c are unchanged from chisel70.

## Keeping the reserved position on each petal

[compass62.py](compass62.py) continues compass60. At the reserved position of a first petal the central partner, when needed, is available on **every** other petal. This holds since in this case the pencil center misses the actual chosen ordinary interval, and every petal has a central hit. When the pencil center is central there is no need for a separate partner at this reserved position. The central discount is consequently valid for any choice of second petal at that position. Retain all dj first positions including the reserved ones, replacing E(j) by min(E(j),E(j−1)) in the new deduction. The earlier exclusions and the cheap threshold are unchanged. In addition to H(x)/(d−1) in compass60 use the upper fee for a single list at x on its allowed gaps, as in vane70. For this calculation keep the exterior split fixed while summing the smallest dj savings, then minimize over that split. The earlier bound omitting the reserved positions remains available. At h=k the through-center list can independently use the vane70 saving with k+1 in place of k in its list bound and minimum size k+1. This only weakens its cheap threshold. On the h>k side use the existing through-c savings. The unused intermediate [compass61.py](compass61.py) allows the exterior split to vary among first positions.

## Common partners for several first hits

[press70.py](press70.py) adds an estimate for m lists of r identical partners each. These arise for two witnesses on their differences. In the partial-witness calculation the first hits in the overlap outside the third witness all have the same remaining partners of the third witness. The two differences of the original witnesses give another group with identical partners. At most one list has a separate central partner removed. A padded common partner set can be used throughout a group, completing it disjointly from the first hits. For a first witness padded on its difference choose added first hits outside this partner set. It suffices that the m first hits be distinct and outside the common partner set. All sizes used here allow these choices.

At fixed n,h,t let E=E(r) in the notation of vane70. The additional procedure is used only for E(r−1)≤E and t=2. Use the smaller of E and the maximum fee on the actual partner gaps as an upper bound on the fee at a first position x, allowing all r positions even if one is removed. Suppose the sum of those fees is at most B. The additional saving guaranteed beyond the existing central discount is

    max(0,mE−B−(E−E(r−1))).

The subtraction allows for the one possible central partner. Compare this estimate with the positional savings for this group. One may add the positional savings for disjoint remaining lists to this estimate, and separately keep the positional savings using all first hits at once.

[jointfees.py](jointfees.py) starts B at max(0,mE−10) and raises it to cover any larger possibilities. If the total is larger, its largest summand is at least floor(B/m)+1. Put a first hit with largest summand at zero. Enumerate the left and right fee masks of ferry70 attaining this threshold. The mask identifies signed positions of actual partners, at most r in all. The remaining positions of the common set can be chosen arbitrarily, preserving the total span at most n−1 and avoiding zero. With more than two unspecified partners the program can simply allow m times the selected mask fee, since the selected summand is largest.

Otherwise enumerate every completion and normalize the common partner set by translation and reflection. For each such set calculate the upper fee at every feasible first position, outside that set and with span at most n−1 together with it. Sum the largest m fees and raise B to at least this number. These m positions need not fit on the board simultaneously, which only increases the estimate. Zero fees can be omitted from this summation. A return of zero saving on reaching the original cap needs no further enumeration.

    python3 -I -B vane70.py 73 6 101
    python3 -I -B compass62.py 62 6 62
    python3 -I -B press70.py 61 5 101

## Four-term cores through c

[keel60.py](keel60.py) uses a variant of pontoon70 for k=5 and h>5. All measured rows have size at least five. In the anchor-specific clipped calculation each one-unit shortfall at size five has a four-term core through c. Count the number N of four-APs through c by placing c at each index i and allowing step d when id terms of board length are available on the left and (3−i)d on the right. Maximize over c. Such a crooked member has a unique core since two different four-APs in it would intersect in at least three terms, forcing equal step and a regular five-term union.

With at most one repeated core, at most N+n−5 size-five rows can produce a shortfall. This allows one per core and up to n−4 total extensions of the possible repeated one. Use the common one-label bound with core length at least five for the rest. Retain the original common bound with minimum core length four as an alternative. The argument applies to lists through c and off c, and to the regular grid estimate when c is in the common intersection.

With two distinct repeated cores P,Q let j be the size of their intersection. Both contain c, so 1≤j≤3. Use the list charges for members meeting both cores and two additional fixed pairs as in the double calculation of pontoon70. For rows missing either core, if necessary order the corresponding two extension labels to give the central discount. Use all three threshold combinations, with the shared partner fees of press70 also available. This bounds the raw count. Subtract just the guaranteed credit for the given case whether many, few or no shorter members. One may take the minimum with the original case-specific net bounds calculated independently at any thresholds. This reasoning permits the registration in marsh70 even on boxes of ordinary parameters.

## Labels forced into a small interval

[scow60.py](scow60.py) continues ridge60 on the h=k paired branch with no partial witness. Let C be the square's central segment [p−q₀,p+q₀], which contains an actual ordinary member. Use it only when both arm lengths exceed q₀. The k-member Y disjoint from P has a point in C. For every x in the common core P we therefore have a partner y in C distinct from x. Let Zₓ be the largest cost of an ordinary pair x,y over such y, allowing an infinite price when no saving is available. Take the lists through P in decreasing order of F(k)−F(k−1)−Zₓ. The list at index i starting from zero saves at least

    max(0,F(k)−F(k−1)−Zₓ−i).

Indeed order these first hits and take the accompanying partner separately where beneficial. The saving in ridge60 still applies since it allows removing one partner on every list. Here take the minimum of the total position saving over exterior splits compatible with the entire progression P.

If P misses C, each extension label lies in C by intersection of its own member with the actual central interval. For a possible label y test that P together with y is compatible with the ordinary intervals. First use the absent rectangle test limits of phaseband4, with the distances to its nearest left and right terms inside J, or the full arm lengths for an empty side. Second, if y does not give an immediate regular extension, then no two consecutive terms of P inside J can be covered together with y by an ordinary interval unless y is their midpoint. If y lies between them the midpoint is necessary by equal gaps. Otherwise a progression through these two consecutive terms in the ordinary trace must have their step and reach y, forcing the whole extension to be regular. The direct test uses only guaranteed coverage, from the same arm or an opposite-arm rectangle of area greater than z. Thus all actual labels survive. There must be at least as many surviving positions as extension labels. On the class missing P take the largest ordinary pair price over the surviving positions as an additional upper bound, since every row in that class contains all extension labels.

## Packing five-term cores when there are shorter witnesses

[seam73.py](seam73.py) allows the five-term core argument also on the shorter-member alternatives at k=6,h>6. All measured size-six rows continue to contain c. If two such rows meet in three or four terms, the shortest avoider of an intersection point other than c has size at most six and contains c. Hence it gives a partial witness exactly as before, with padding if needed. The same argument works for a single repeated five-term core. The two-repeated-core estimate uses no lower bound on the shorter members. These raw estimates subtract only the credit of the applicable alternative. With no repeated core retain that alternative's already established list bound, now using the smaller shortfall supply. The overlap-two calculation for the case without repeats is used only in the absence of shorter members.

An independent bound on the raw number of measured crooked rows from barge70 can be combined with all these estimates before comparing with the regular losses for each position of c. This uses the unrestricted one-label bound W and subtracts just the credit of the current case. It does not need a common choice of the first and partner lists.

## Private triples across exterior pairs

[triples73.py](triples73.py) improves the barge70 bound by summing private triples. A triple is private to a member X whenever no progression contained in X contains the triple, since any other member containing it would give such an intersection progression. Consider X of size at least six and fringe at least two. A consecutive pair x,y in X fixes the step of every progression in X through that pair. The maximal segment of that step through x,y leaves at least two points of X outside, each making a private triple with x,y.

If X has at least three exterior positions then **at least three private triples contain at least two exterior positions**. Indeed, two different consecutive pairs with both ends exterior already suffice, since their private triples can coincide at most once. This covers at least four exterior positions, or three all on the same side. By reflection the only remaining case has two exterior points x<y on the left and a third point z on the right. Let g=y−x and let Q be the maximal segment of step g through x,y. It suffices to treat exactly two points outside Q. Then Q has at least four terms.

* If z is outside Q, take the triple y,z,y+g. Any progression spanning it has step dividing g. At step g the progression extends by x and reaches z, which would put z in Q. A smaller step d requires both y+d and y+g+d in X, distinct points outside Q strictly before z since y+2g belongs to Q. This is also impossible.
* If z belongs to Q then Q runs from x to z and both remaining points are in the interior, off its grid. If neither pair x,z or y,z yields another private triple using one of the two off-grid points, those two points form a set invariant under reflection about each of the midpoints of x,z and y,z. Indeed an anchored progression reaching an off-grid point also reaches its reflection, still off the grid. The composition translates this finite nonempty set by g, a contradiction.

For a row with exactly two exterior points, the preceding barge70 analysis bounds the shortfall from three private triples with that pair. More explicitly, on the same side the case g<r₀ has no shortfall, while the other permitted cases have the interleaving and terminal allowances from same in barge70. For anchors on opposite sides use the progression exceptions there and, when z denotes a positive uncovered count, the nonprogression allowance terminal plus nonpure. With zero uncovered count only progression exceptions are needed. These estimates bound a total shortfall and do not require that the entire capacity on any pair be available. If the stated tests for these bounds fail, keep the old estimate.

There are binom(o,2)(n−o)+binom(o,3) triples with at least two exterior positions. Add the total two-exterior shortfall just calculated and divide by three, rounding down. This bounds all measured rows of fringe at least two having at least two exterior positions. Add the unchanged bow and farrows bounds for zero and one exterior position, respectively.

## The first branch at equal avoiding sizes

[tall61.py](tall61.py) uses the lagoon60 division and the central discount from delta90 also in the first alternative with more than k shorter members. The two-witness calculations have the same order described in bow.md. In the repeated shorter-core case set j=k−2 and take the partial witness as in rods.md. A central hit in the common part with that witness is taken first. A central hit in the rest of the core can be taken immediately after this common part, paired with a central point of the partial witness outside the core when necessary. If the core misses the chosen central interval, the two extension labels used for rows missing the core are both central. On this last list one partner and j prior exclusions still total at most k. Hence the uniform central deduction of delta90 applies in all these cases. One also keeps the old adjcost independently.

At exact geometry apply the distinct-position estimate of vane70 to all first hits. Here there are at most k partners on any list and k−1 prior first hits. Using k+1 as the corresponding size parameter in dues is conservative. The lists through a common intersection and then one difference still have distinct first hits, as do the core and the first extension label of the shorter-core case. Use K=k on the first two alternatives of lagoon60 and K=k+1 on the third. All three include the raw estimate of triples73 when applicable.

    python3 -I -B keel60.py 61 5 61
    python3 -I -B scow60.py 61 6 63
    python3 -I -B seam73.py 73 6 101
    python3 -I -B triples73.py 73 6 101
    python3 -I -B tall61.py 61 6 61

## Common second witness across a repeated core

[sail62.py](sail62.py) continues scow60, in the part where the common core P misses the selected central interval. The k-member Y disjoint from P supplies the **same** partner set on every first-hit list through the j=k−1 positions of P. With s distinct extension labels at least s of these k positions are among the surviving label candidates. At each position y off P add the positive fees v(|x−y|) for x in P such that the ordinary pair price is above the cheap threshold in ridge60. This overestimates the total fee incurred by y. Allow o exterior points on each side. Take the s largest totals at candidates, then the k−s largest remaining totals at any positions. If these sum to B, there is an additional saving jE−B beyond the central discount, with E the lesser excess at k−1 and k in ridge60. Use the larger of this and the saving calculated there.

For a further restriction put a and b equal to the first and last label candidates. Consider y in J with an ordinary interval guaranteed to contain y and all the candidates. This holds on one arm or when the endpoint rectangle of the span of a,b,y has area greater than z. If y belongs to Y, its trace on this interval is a progression of at most k terms containing at least two actual labels. The step is at most b−a. Outside [a,b] at most k−2 steps are available from a label to y. Thus y must lie between a−(k−2)(b−a) and b+(k−2)(b−a). Only the corresponding guaranteed exclusions are applied.

    python3 -I -B sail62.py 61 6 63

## Separate credits on the first branch

[tall62.py](tall62.py) retains the computation of tall61 but keeps apart its four possibilities with few shorter members. Writing G for gain(B), the case containing a member of size at most k−2 uses credit G−k for the regular losses without a deduction from the list cost. A unique shorter member of size k−1 uses G−1, two through k shorter members all of size k−1 use G−k, and a partial witness without shorter members uses G. In these last three cases the same credit is already subtracted from the list cost. The cases with many shorter members and with no shorter or partial witness are unchanged.

    python3 -I -B tall62.py 61 6 61

## Private pairs inside the ordinary union

[torque73.py](torque73.py) bounds the total clipped charge through a root c in J. Put T equal to its u uncovered neighbors in J. A pair of positions in J off c is *free* here if it is uncovered or both endpoints are in T. A pair in X off c is unspanned if no progression contained in X passes through c and that pair. An unspanned pair is private among members through c, by the intersection condition.

**Lemma.** For a crooked member X contained in J through c, with at least four terms, the number of free unspanned pairs in X is at least the fringe f(X), the size of X minus the maximum length of a progression in X. With at least five terms it is also at least the clipped charge b_c at either threshold one or two, where the longest progression in that charge must pass through c.

Translate c to zero and reflect to make T positive. Choose a nearest nonzero point d of X of either sign, allowing a tie. Let P be the longest consecutive segment of step |d| containing 0,d in X. Every y outside P forms an unspanned pair with d, since a progression containing 0,d has step |d|. If this pair is not free, d and y must both be positive and y must lie in T. Indeed an ordinary interval covering opposite signs contains zero. On the same side the farther point is y and coverage of 0,y would also cover d. The negative side has no uncovered neighbor of zero.

If −d belongs to P, replace an omitted pair d,y by −d,y, which is unspanned by the same step argument and necessarily uncovered. Otherwise if 2d belongs to P then any such y is strictly between d and 2d. In fact y>2d would put it in an ordinary interval containing d and 2d, hence on their consecutive extension in X. For d<y<2d the pair y,2d lies in T and is unspanned, since any step of a progression through 0,2d is d or 2d by minimality of d. These replacements give distinct pairs, one for every point outside P. This proves both conclusions if P has at least three terms.

If P has two terms let q be the number of omitted pairs. For q>0 the ordinary interval covering d and the last omitted point shows that the trace from d to that point is a progression d,y₁,…,y_q. All points between d and that point are indeed omitted, since P has two terms and the same interval covers them with d. Each y_i,y_{i+1} lies in T and is unspanned. Any progression through zero reaching both consecutive points must have their gap as step and so contain d, impossible. Thus the free count is at least |X|−3, sufficient for the clipped claim. It also suffices for f(X) whenever q≥2. For q=0 the original pairs suffice. For q=1 the only outstanding case is when X contains no progression of length three. An additional point y′ off 0,d,y₁ then forms an unspanned pair with y₁. This pair must be uncovered for negative y′. Positive y′ belongs to T since an ordinary interval covering zero and y′ would also cover d. Thus the pair is free and the lemma follows.

**Application.** On the through-c list charge first the rows meeting the exterior, using F(o) in the notation of ferry70. The remaining rows are inside J. By the lemma at K≥5 the whole cost at either t is at most

    F(o) + z + binom(u,2).

Here b_c is the charge in [bridge.md](../algebra/bridge.md), bounded in each assigned pair class by b_cy. Every one-unit shortfall at threshold two has a core through c. If c has nearest board endpoint distance i then d=i+1−o lower bounds its depth in J. For d>0 we have u≤floor(z/d), and at most the larger arm length minus one uncovered neighbors.

Alternatively charge all rows meeting the exterior or T at price F(o+u). This option is used only if o+u<h−1. A remaining crooked X must have nonempty arms on either side of c, of the form c−ia and c+jb, respectively 1≤i≤m and 1≤j≤l, with a≠b. Each arm is forced by an ordinary interval containing c and the farthest point. A spanned cross pair must be at two distances divisible by lcm(a,b), since every progression through c and both points contains a step in each direction from c. Hence at least ceil(ml/2) of these pairs are unspanned. They are uncovered, and cannot be among the du or more uncovered edges in the rectangle of c with T. At t=1 we may charge ceil((K−2)/2) distinct pairs per row. At t=2, if both arms have at least two terms, then ml≥2(K−3) so there are at least K−3 pairs. With one arm of length one the other arm with c gives a shortfall at threshold two and at least (K−3)/2 pairs suffice. Thus the extra cost on top of F(o+u) is bounded by floor((z−du)/ceil((K−2)/2)) at t=1 and floor(2(z−du)/(K−3)) at t=2. Maximize this alternative over possible u.

Each new bound applies to an arbitrary subfamily through c, independent of the original list. Deduct its positive saving against the lesser of F(h−1) and F(h) in addition to the original central discount as in chisel70. Retain the greater of this deduction and the prior deduction in stem. These improvements are only used for h>k on exact ordinary parameters.

[tide73.py](tide73.py) imports the cluster calculation of [clusterrun62.py](../algebra/clusterrun62.py) and then applies the same rooted improvement, with compass62 and sail62 also available.

    python3 -I -B torque73.py 73 6 101
    python3 -I -B tide73.py 67 6 102
