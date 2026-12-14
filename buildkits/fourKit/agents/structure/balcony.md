# A conditional extension of the ordinary square

This note supplements the cloud56 and fern56 proof on the k=h=4 branches. The sources [balcony57.py](balcony57.py) and [balcony58.py](balcony58.py) import those earlier modules from the local [fjord directory](../../independent/next279/fjord/algebra/). The old support and regular-budget deductions stay in place. We sharpen only the count of the measured crooked rows.

Use a common pivot p of the ordinary members. The left and right arms in their union J have lengths A,T including p. Let o count points outside J. An ordinary endpoint cell (i,j) with endpoints p−i,p+j is uncovered if no ordinary interval contains both endpoints, with z such cells. Write e for the remaining absent cells. The numbers z,e can also be upper bounds. Coordinates increase outward. The uncovered cells form an increasing set, and let R_i and S_j denote the numbers of uncovered cells at fixed i and j respectively.

Use the original square parameter Q with Q²>e. All coordinates strictly below Q in both dimensions are covered. In the case considered for the extension (Q,Q) is uncovered, so the corner of size U=(A−Q)(T−Q) is forced. When only an arm lower bound a is available the old proof truncates Q at a. At that endpoint one uses U=0 and does not apply the extension.

Let i,j now denote the nearest terms of a measured crooked row to either side of p, truncated to Q on a missing or remote side. First include p as a root. On rows missing p the rectangle with coordinates strictly below i,j must be absent, as every such interval misses that row. Let r be the largest i with j=Q and s the largest j with i=Q, using zero when there is no row of that kind. This uses (r+s)Q−rs absent cells. The old method pays through the r,s positions nearest the pivot on their respective sides. Remaining groups have r<i<Q and s<j<Q. The number of rows in each such group is at most o+R_i+S_j by the two consecutive anchors and the bound on private positions in [field.md](../algebra/field.md).

## Extending to the left when s is positive

Assume

    (A−Q)(Q−s) > z−U.

Then (Q,s) is covered. Otherwise the rectangle [Q,A−1]×[s,Q−1] supplies the prohibited extra uncovered cells. In particular every currently relevant pair at i=Q and j≤s is covered, as are the endpoint cells below it.

Increase the left cutoff to Q+1, leaving the right cutoff Q. The left strip width r does not change. The maximum right hit with left distance at least Q+1 now gives a width j₀≤s. To see that no row has both sides truncated at the new cutoffs, it suffices to use the earlier covered Q by Q square. The two strips now account for rQ+j₀(Q+1)−rj₀ missing cells in the covered part, so write

    P=e−rQ−j₀(Q+1)+rj₀,      t=s−j₀,      b=Q−1−max(r,j₀).

If t>0 the original s is attained at an actual left distance Q. Thus the remaining nearest-pair downset H contains the full rectangle

    r<i≤Q,     j₀<j≤s.

Here H can be enlarged to the downset consisting of all indices with their initial rectangle missing, restricted to i≤Q and j<Q, omitting i=Q,j>s. This omission loses no assigned group by the definition of s. All such pairs are covered and each requires a distinct covered but missing endpoint cell at (i−1,j−1). These cells lie outside the two reserved strips, so |H|≤P. In particular C=(Q−r)t≤P, and an alternative with C>P is impossible.

Use the ordinary through-root charges exactly as in cloud56, with j₀ taking the role of s. In its restriction on the farthest possible partner for a first root at distance i>0, use opposite cutoff plus floor(P/i), since beyond that cutoff the additional rectangle needed by the first root is charged to P. In [balcony57.py](balcony57.py) the right root has the enlarged opposite cutoff Q+1. All corner and square constraints still use the guaranteed original Q and U. The extension may also be applied after reflection.

## The extra row of the downset

Remove from z−U all uncovered degrees at the r+j₀ charged strip roots. There is no overlap among them, since all pairs of strip positions are covered. On the remaining left and right coordinates below Q write

    E=Σ_{r<i<Q} R_i,         D=Σ_{j₀<j<Q} S_j.

Their contributions are disjoint from one another, from the strips and from the corner. The earlier averaging argument bounds the left contribution below Q by PE/b, since the group multiplicities are nonincreasing and the degrees nondecreasing. The right contribution is at most PD/b. In addition there are t groups at i=Q. For t=0 nothing further is required.

For t>0 write R_Q=T−Q+x. Here x≥0 counts extra columns below Q uncovered at row Q. We have x<Q−s by coverage. Each of these x columns contains at least A−Q uncovered cells. In the Q−s−x columns starting at s and preceding them the lower bound is S_s. Consequently

    D ≥ x(A−Q) + (Q−s−x) S_s,
    v = floor((D−x(A−Q))/(Q−s−x)) ≥ S_s.

The C groups in the full rectangle contribute at most Cv to the right sum. The remaining right coordinates s<j<Q still have nonincreasing multiplicities, totalling at most P−C. Hence an alternative right sum bound is

    Cv + (P−C)D/(Q−1−s).

The extra term, scaled by b, beyond the previous PE+PD for both sums is therefore at most

    b t (T−Q+x) + min(0, b C v + floor((P−C) D b/(Q−1−s)) − P D).

Maximize this integer over x and D in the indicated ranges with D≤z−U. The floor is valid since the quantity being bounded is integral after scaling. If (P−C)b≤P(Q−1−s), the expression is nonincreasing between successive changes of v, so it suffices to take the first D in each block of length Q−s−x. Otherwise test all D. Combine the result with P(z−U) and the strip terms including their individual degree deductions, divide by b rounding down, and add the exterior allowance Po. The original symmetric estimate remains available for every choice of r,s. Successful coverage of that choice by either argument suffices.

## Discrete rearrangement without strips

[balcony58.py](balcony58.py) has one further deduction at r=s=0 in the original square estimate. Put b=Q−1 and let H now denote an upper bound on the number of nearest-pair groups. For two oppositely ordered nonnegative integer sequences of length b and sums H and D, respectively, their scalar product is at most

    f_b(H,D) = hD + qd + max(0,q+v−b),
    H=bh+q,   D=bd+v,    0≤q,v<b.

In fact balancing either sequence as equally as possible can only increase the product. Transfer one from the last maximum to the first minimum whenever the difference is at least two. The order is preserved and the transfer takes weight to a coordinate where the other sequence is at least as large. Repetition terminates by the sum of squares. Evaluating on both balanced sequences gives the formula.

For fixed H this expression is nondecreasing and superadditive in D. Apart from hD it counts the ones in the first D positions of the repeated block of b−q zeros followed by q ones. Any consecutive segment of length D has at least this many ones. Thus the two sums of degrees below Q can be combined by evaluating f_b(H,z−U) directly. At zero strips the root charge has no degree deduction, so it is separate from this replacement.

    python3 -I -B balcony57.py 60 4 41
    python3 -I -B balcony57.py 64 4 41

## Several consecutive extensions and terminal degrees

The script [balcony64.py](balcony64.py) also tries increasing the left cutoff one position at a time. It tries the next shift k only after handling all cases at the preceding shifts in which the right strip could shrink. Thus at the beginning of shift k the old right width s is still attained with leftward distance at least Q+k−1. Replace the previous coverage condition by

    (A−Q−k+1)(Q−s) > z−U.

Now P=e−rQ−j₀(Q+k)+rj₀, C=(Q+k−1−r)t, and the initial rectangle goes up to Q+k−1. Up to k rows of that rectangle can extend beyond the original square. Use the largest degree R_{Q+k−1}=T−Q+x, with

    x<Q−s,    D≥x(A−Q−k+1)+(Q−s−x)S_s.

Change the resulting v accordingly. The extra left sum is at most kt(T−Q+x) instead of t(T−Q+x). When j₀=s the extra sum is zero and the next shift is needed only if this last case has not yet passed. The earlier arguments otherwise remain unchanged.

For o=0, suppose 2Q+j₀+1≥A. In an extra group (i,j) the nearest anchors x₁=p−i, y₁=p+j have gap g=i+j. Then x₁−g lies off the board. Pay at most S_j rows having a left private position. Every remaining crooked row needs one or more right private positions from the R_i available, where private positions are those outside its maximal consecutive g-section through the anchors. If only one such position is used, the size at least four forces y₁+g on the board and in the row. The whole right trace is a progression, and the only possible unique extra position is the midpoint of y₁ and y₁+g. Indeed an initial gap g on that side forces all its positions onto the consecutive g-section, so an extra position must occur strictly between those two. Consequently the additional cost beyond S_j is at most

    floor((T−Q+x+[g even and i+2j<T])/2).

This replaces each of the kt copies separately when eligible.

[balcony65.py](balcony65.py) adds one restriction if all strip roots lie on the same side. Suppose these roots are rightward at positions 1 through s and fix the last uncovered degree Y at s. Then Y≤z/(T−s) and the degree at i<s is at most

    min(Y,floor((z−(T−s)Y)/(s−i))).

The columns from i up to s−1 have at least that degree at i and the remaining T−s columns have at least Y. Maximize over Y. Reflect if required. It is also legitimate to omit arm lengths violating the lower bound on |A−T| from the current parameter box.

## Marks on unused nearest-pair positions

The scripts from [balcony64.py](balcony64.py) use another bound in the original square when m=0. In this paragraph H denotes the upper allowance on the number of groups, assumed positive and at most b², where b=Q−1. Enlarge their downset to exactly H cells if necessary. Empty groups pose no problem because we charge from the full private-position allowance. Use oH before making deductions, without the separate equal-gap exterior rebate.

For the group at (i,j) the raw available positions are the o exterior points and the terminal R_i and S_j interior positions at the right and left respectively. Each row uses at least one, and all its positions outside its maximal g-section are private to that row in this group. An unused position gives a saving of one. A row occupying k≥2 positions gives a saving k−1≥k/2. A row using exactly one available private position is called a singleton in this calculation.

Write W for the largest first coordinate of a group. Consider groups (i,1) and (2i+1,1) with both first coordinates at most W. Let g=i+1. Suppose

    T−floor((z−U)/(b+1−i)) > 1+2g.

All R_i right private positions then lie farther than p+1+2g. For each such position w consider its availability in both groups, which follows by monotonicity of R. If it is used by a singleton in the first group, that row has no term p+1+g. Otherwise the right trace in J is a progression beginning with gap g through w, so w is in the maximal section. Hence the g-section extends to the left through p−(2i+1), by size at least four. No row of the second group can then contain w. An intersection with that singleton would contain the two consecutive anchors at gap 2g and w, requiring p+1+2g in the singleton, an impossibility. Mark the unused position of the second group in this case. Otherwise mark w in the first group, which is unused or on a row occupying at least two positions.

If 2i+1≥A+o there is no left extension by g even on the whole board. Use a second type of mark provided p+1+g lies in J or outside the whole board. A singleton using a right interior private position must then have this next section term and use a midpoint, as in the argument above. The midpoint case requires R_i≥2 because p+1+g is still farther to the right. Thus at least half of the R_i positions are unused or on rows occupying multiple positions and can be marked.

Apply both tests also after reflection. Each slot is marked at most once as a source, since 2i+1 cannot be both at most W and at least A+o. A slot can be marked as a target at most once, and then it is unused. The reflected tests involve disjoint positions even at (1,1). Hence the savings are at least half the number of marks.

As an independent alternative take just the first mark at i=1 in one orientation. If additionally 2 floor((z−U)/b)<T−1, no row in this group uses two of its right interior private positions. In fact their difference is at most R_1−1. The right trace is a progression, so its first gap from p+1 is at most R_1−1. The next point then lies in the ordinary union through the anchors and forces gap 2, excluding any right interior private position. Thus the saving is a full R_1 when W≥3 and both tests apply.

To evaluate these estimates, let h_i be the number of groups with first coordinate i. These weights are nonincreasing, positive through W and zero afterwards. For the raw product with the nondecreasing R_i, balance the first W weights as equally as possible by discrete rearrangement. The mark deductions depend on W and i only as coefficients of R_i. In quarter units subtract two from the coefficient for the first mark test, and one for the second. The independent full test uses four at i=1 and no other deductions.

Maximize these linear functions over nondecreasing integral R_i with given upper sum D. Such a sequence decomposes into indicators of terminal segments. Each segment costs its length and contributes the sum of corresponding coefficients, which gives the unbounded integer recurrence in collision_tab. It is permissible to use a smaller total or to allow too many placements of a segment. The later initialization also bounds the number of length-one segments by T−1. Split the total degree allowance z−U between the sides. Both support widths cannot be smaller than ceil(sqrt(H)) by their product. Take the best of the simultaneous marks, either independent full test with the ordinary rearrangement on the other side, and the earlier estimates.

## Repeated short rows at the central roots

This section proves [petal64.py](petal64.py). Assume that every selected strip root c, including p, is covered with every point of J. This is guaranteed when d=min(A−r,T−s)>z. Also require that 2d exceeds the largest possible distance from any of these roots to a board endpoint. Put v=|J|−1 and M=1+r+s. Assign each measured crooked row containing a selected root to its first such root, in any fixed order.

An unspanned pair off c in X means a pair such that X contains no progression through that pair and c. It is private in the whole class through c. A pair in J off c that is unspanned must be uncovered, since for points on one side of c there is an ordinary interval from c to the farther point, and an interval across c contains c automatically. The total private-pair capacity for all M roots, allowing each pair its own root, is therefore at most

    F=M(o(n−2)−binom(o,2)+z)−o binom(M,2).

Indeed a later class omits all prior roots and hence all pairs between them and the exterior. If P_i counts assigned rows having at most i unspanned pairs, then 3R≤F+P₁+P₂ by privacy and the existence of at least one such pair in every crooked row through c.

For P₁ use the three shapes from [onepair.md](onepair.md). At c in zero-based coordinates on J, relative shape d·{0,1,2,−2} requires c±2d available and its private pair at offsets d,−2d either exterior at one end or across the pivot with uncovered rectangle of area at most z. In the two remaining shapes the private pair d,4d or d,6d lies on the same side of c, hence requires an exterior position. The board for testing availability may be enlarged by o positions at both ends. Counting even both positive-ratio shapes separately is safe.

In P₂ allow z+binom(o,2) per root for any unspanned pair in J or any unspanned pair with two exterior positions. At size at least five the remaining rows inject into slots d,md with m among −2,−3,4,6 by onepair.md. An endpoint has to be exterior. This also holds for the exceptional fractional assignment with private pair 2d,3d mapped to d,6d. At least one of 2d,3d is exterior and then so is 6d. At size four allow the two applicable P₁ shapes once more with an exterior endpoint. The remaining rows of size four have exactly two unspanned pairs, both between J and the exterior.

For each remaining row write Y for its exterior support. Its size is one or two since the unspanned pairs are across the partition. In the latter case Y is a reflected pair about c. Indeed the two exterior positions are spanned together through c and the corresponding progression has just three terms. The distance assumption excludes doubling, leaving just reflection. Every such row uses the two pairs between its interior points other than c and Y. With Y fixed those interior points are disjoint across its rows. Call Y rich at c if it occurs at least four times. Two rich supports at distinct roots must intersect. The later rows omit the earlier root and have at most three interior points, so without a shared exterior point a single later row cannot meet all four earlier disjoint interior petals.

If two rich supports at one root are disjoint, rich supports at other roots must be reflected pairs taking one position from each. With two reflected supports there are two possible cross choices joining opposite sides, and those choices are disjoint and have different midpoints. With a singleton there is at most one choice. Hence only one rich support is possible among the other roots. Its count is at most v, and at the first root at most floor(ov/2) rows are possible by their two cross pairs.

Otherwise all rich supports are pairwise intersecting. The possible pairs form a bipartite graph so there is a common exterior position y whenever there is a rich support. As c ranges through the roots, at most q=min(M,floor(o/2)) distinct reflected pairs about these roots contain y. Their partners lie in the opposite exterior interval, have the same parity, and are distinct. The count of rich rows at these q roots is at most qv by the cross positions with y, and each remaining root has at most floor(v/2). Independently the total rich count is at most floor(Mov/2). Finally the nonrich supports contribute at most three times Mo+floor(o²/4), since each pair has a unique midpoint. These are the terms of potential.

    python3 -I -B balcony64.py 63 4 41

## Arbitrary interior traces with one or two exterior points

[petals67.py](petals67.py) supplies an alternative. One may first remove from J all points uncovered with at least one selected root. These are terminal strips of widths x on the right and y on the left, the degrees of the outermost left and right selected roots. Use x=0 when r=0 and y=0 when s=0. Bound them by the same uncovered rectangles as in cloud56. The residual uncovered count is at most

    z−x(A−r)−y(T−s)+xy.

This uses the union of two rectangles, each outside the remaining interval. In particular all pairs of a remaining point and a selected root are covered as required. The next argument uses this smaller interval as J, the enlarged exterior, and the old actual intervals for coverage. All parameters refer to these adjusted values. Retain the distance condition 2d above.

Charge rows with an unspanned interior pair separately, at most Mz. Among the rest their interior trace P is a progression through c. Indeed an unspanned pair in P would also be unspanned in X by interval restriction. Write t for an integer threshold from four through seven. The capacity of cross pairs is

    O=o(Mv−binom(M,2)).

Rows with an unspanned exterior pair can be charged to this capacity with an allowance of (t−1)binom(o,2) per root toward t per row. Those having a cross unspanned pair need at most t−1 more each. For the others with P containing at least two terms, choose a nearest nonzero interior point about c. If it is a nearest nonzero point of X then the maximal run through it and c contains every exterior point, by the absence of unspanned cross pairs, and contains P, impossible. A strictly nearer exterior point would force an unspanned cross pair with the nearest interior point because their distances differ and are less than twice the smaller. In the last case P={c}, at least three exterior points occur. Spanning two of them through c would require reflection, since no progression through these exterior points alone with c can use two positions on the same side. At least two exterior pairs are unspanned, enough for t.

For all remaining rows every pair of exterior points is spanned together through c. Divide them into uniform rows with every cross pair unspanned, and the rest. On a uniform row Y must be a singleton or a reflected pair, by the same distance argument. Its cross slots are all private. It pays t if P has more than t terms, and at least two otherwise. Bound the number of shorter uniform rows as follows.

* Rows with another selected root are at most o binom(M,2) by charging their cross slots from an exterior point to a later selected root. Set them aside in this short-row count.
* For the others call a support rich if it has more than t short rows. Any other short support at a different root must meet it, since such a row avoids the rich root and has at most t interior points. This argument is symmetric in the time order of roots since all multiply rooted short rows have been set aside.
* With no rich supports the bound is t(Mo+floor(o²/4)). With two disjoint rich supports at one root the other roots admit at most one short reflected support altogether by the earlier cross-choice argument. Absent such a support the bound is floor(ov/2). If it exists the original root has at most 2v short rows meeting that exterior pair. The remaining supports there are nonrich and avoid those two positions, giving at most t(o−2+floor((o−2)/2)) more. Add v for the other root and retain also the limit floor(ov/2) at the original root.
* Otherwise any rich supports form an intersecting family with common y. If a singleton is rich, at every other root all short supports contain y. At its own root at most v rows use y, and at most t(o+floor(o/2)−1) further rows occur. If just one reflected support is rich, use this latter bound there. At any other root at most four supports can meet that fixed pair, two singletons and at most two reflected pairs, all nonrich. If at least two reflected supports are rich and no singleton is rich, two such supports have distinct roots. All short supports at other roots contain y, since the two other endpoints lie on the same side. At the two original roots at most two nonrich supports each can avoid y and meet the other rich pair. This gives Mv+4t.

These bounds with the set-aside rows and the independent limit floor(O/2) give many. Their cost supplement is (t−2)many.

It remains to price nonuniform rows. Place c at zero. Some positive or negative exterior point y is spanned together with an interior nonzero point b. Let d be the step of the interior trace P. The witnessing progression has a nonzero term next to zero in J, so its step is a multiple of d. Thus y is on the d-grid. Every other exterior point is on that grid too by its own spanned pair with y. If a witnessing progression for that pair has no nonzero interior point, the exterior points must be opposite reflections.

Take a point y outside the maximal d-run of X through zero, choosing one spanned with a nonzero interior point if possible. For its price orient its side positively, put g=|y|, R=g/d, and let m,h be the available interior lengths on this and the other side, excluding zero. Necessarily d<g. Every index u on an arm of P coprime to R forms an unspanned pair with y. Indeed a progression through it, y and zero must have step d and would fill the gap. In particular the available pairs of y with +d or −d in P are private.

If y has a witness through a nonzero interior point then the witnessing step is ad for some divisor a of R with a≥2. For a<R its first positive term is inside J by the distance bound. All positive multiples of ad up to m on the way to y belong to P. Charge this row at the slot (y,+d) with lower cost the number of positive indices coprime to R up to a floor(m/(ad)). If a=R, a negative point at distance g must belong to P. Charge (y,−d) with the corresponding coprime count up to R instead.

If no nonextending y has such a witness, choose a nonextending y and a different exterior point having a witness with some nonzero interior point. Spanning the two exterior points together cannot use an interior point other than zero, so the second point is −y. It then belongs to the maximal d-run, by the choice of case. Charge (y,−d) using all indices up to min(R,floor(h/d)) on that side, which is valid also when −y is itself interior. The program takes an extra harmless option on the positive key when the full negative length is available.

The total cost supplement in layer is the sum of positive parts of t less these guaranteed costs, once per possible private slot. Maximize bills over the common exterior split. Add this sum, the two previous supplements, and O, divide by t rounding down, then restore Mz. No use of any unspanned pair outside the specified budgets is needed.

## The immediate extension at an exterior point

Use [extend74.py](extend74.py) when r=s=0. For specified nearest anchors p−i,p+j a point at p−(2i+j) or p+(i+2j) cannot be a private position. If present it extends the consecutive section. In particular, if ℓ of the o exterior points are on the left, remove the two indicators

    [A≤2i+j<A+ℓ],     [T≤i+2j<T+o−ℓ]

from the available slots for this group. Enlarge the group downset to H cells, where 0<H≤b² and b=Q−1. Empty groups have nonnegative remaining capacity.

For a fixed downset balance both terminal degree sequences over their b positions, since their multiplicities are nonincreasing. It is safe to increase their combined sum to D=z−U. Write the two sums as bd₁+x and bd₂+y for 0≤x,y<b. The common base is H(o+d₁+d₂). The residual weight of cell (i,j) is the sum of [i>b−x] and [j>b−y] less the two removed indicators. Iterate x from zero to min(D,b−1). Then d₁+d₂ and y are determined. If H(x+y)/b already suffices, balancing gives the desired bound. Otherwise maximize the residual weight over all downsets of H cells for each ℓ.

The recurrence dp has state given by the number i of columns processed, a lower bound j on the last height and exact area u. Start with value zero at u=0 and impossible entries for other areas. To append an exact height j, take the previous entry with lower bound j and area u−j, and add the weights of the first j cells in column i. Take descending cumulative maxima over the height for the new table of lower bounds. The cutoffs j≤H/i and ij≤u≤j+b(i−1) hold for every candidate with exact last height j. The final entry at height bound zero and area H is the required maximum.

## Doubling at the pivot

Assume o=0 and measured size at least four. The traces of a crooked row through p on both weak sides of p are arithmetic progressions since the extreme ordinary intervals each reach p. There are terms on both sides, with respective nearest distances a,b that differ. Choose a side with at least two noncentral terms. Suppose it is the left side, so the row includes −2a,−a,0,b in coordinates about p.

The pair (−a,b) is unspanned through zero. The pair (−2a,b) is unspanned too, except possibly when b=2a. A progression through zero and b needs step b and the term −b, and the negative distances in the row are multiples of a. Both pairs when unspanned are private and uncovered. At the right vertex b let w be the number of uncovered partners on the left. Then a∈[A−w,A−1] and 2a≤A−1, so each active column has

    w ≥ A−floor((A−1)/2).

For a fixed b each nonexceptional row consumes a matched edge a,2a of the doubling graph on the interval [A−w,A−1]. Its components are paths, so matching from the smallest available endpoint at each step is optimal. In [double67.py](double67.py) we can add all possible exceptions at the end, requiring 2a<min(A,T) and uncovered rectangle (A−a)(T−2a)≤z. In [double77.py](double77.py) each specific b instead allows a single vertex b/2 when eligible. Take the greater of the ordinary matching and one plus the matching after removing that vertex.

Count all eligible columns whether used or not. They are the last i right vertices by monotonicity, and there are j eligible rows in the opposite orientation. Their degree totals together are at most z+ij because a cell counted twice must lie in the i by j intersection. For each i compute the best matching sum at each total by adding the columns one at a time in decreasing coordinate order. Allow arbitrary degrees in the eligible range without monotonicity. Combine the two orientations at the largest combined total allowed since increasing a degree cannot lower its matching capacity. Maximize over i,j, returning to the first method when the second is skipped.

For one additional strip root at distance one to the left, suppose its true uncovered degree is x. Then the final x columns on the right must have full degree A−1. The function terminal in [edge77.py](edge77.py) fixes these columns, subtracting their spent degree and applying the same procedure to the remaining columns. The reflected case is identical.

## Interior strip roots

Continue to assume o=0. This paragraph and the next prove the original interior prices of [edge73.py](edge73.py) and [edge77.py](edge77.py). Use p first and then proceed outwards, the left root preceding the right at each equal distance. Consider the left root c=p−i, using coordinates relative to c. Negative terms of its assigned row with zero form a progression of step a when present. All positive terms are strictly beyond p because every prior root is avoided. They form a progression among themselves. The last u positions on that side are the terminal positions uncovered with c. The test requires

    2(T+i−u)>max(A−1−i,T−1+i).

When both traces are aligned with c, meaning both include zero as an endpoint of their progressions, unspanned pairs can only go across zero and must be uncovered. Each row having only one such pair has the shape d·{0,1,2,−2} by [onepair.md](onepair.md), since an aligned crooked row has both signs. In triples we count signed d for which the pair at offsets d,−2d crosses p and the forced uncovered rectangle fits z.

If the positive trace is unaligned, its second term is terminal. Otherwise an ordinary interval through it and c would force alignment. Two consecutive positive terms are then unspanned through c, because their gap would force all terms back to c. In particular if the first term is terminal or there are at least three positive terms, there is an unspanned pair in the terminal strip. At most binom(u,2) rows can be charged that way. What remains has just two positive terms v,y with v nonterminal and y terminal and y≠2v, and at least one negative term −a.

For v≠a and y≠a, the pairs between −a and v,y respectively are unspanned. Indeed an initial gap a is required on the negative side and spanning y would need y=a or y=2a with v=a. If v=a and there are at least two negative terms, −a and −2a each give an unspanned pair with y. The case y=a allows just one negative term by the distance test. Thus the only remaining rows not yet charged two uncovered pairs or a terminal pair have shape

    {−v,0,v,y}    or    {−y,0,v,y}.

Each has an uncovered unspanned pair across c, respectively −v,y or −y,v. At fixed y each v occurs at most once by privacy of v,y. The number of v is at most T−1−h−u where h is the number of earlier strictly right strip roots. Call the support {c−y,c+y} rich if the two displayed forms together occur at least five times at this y. Outside that support and the root, these rows have disjoint petals since each is contained in {c−v,c+v} with distinct v.

Every root has an avoider of size at most four. It must hit each rich support at that root. The supports there are disjoint, so there are at most four. Write X,Y for upper bounds on the right and left terminal strip widths from all selected roots. If min(T−X,A−Y)²>e+z, an actual ordinary member lies strictly within this radius of p by counting missing cells. Every rich support is outside this radius. An avoider must hit that member too, so the bound drops to three. Rich supports at different roots must intersect, since a later row with at most four points avoids the earlier root and cannot hit five disjoint petals. In particular if two occur at one root there is at most one at all other roots, by the opposite-side cross-pair and midpoint argument above. If three occur at a root there are none at any other root. Thus with m=r+s the sum of the rich counts is at most the larger of m and the applicable three or four.

Write j for the number rich at the current root. Its twice-row count is bounded by

    z + triples + 2 binom(u,2) + 4(u−j) + (T−1−h−u)j

before exclusions. The root itself cannot occur in an unspanned pair, and earlier roots are excluded from all later rows. Deduct u for this root and again for each later root from these capacities. The associated uncovered edges are disjoint across roots since the strip positions are mutually covered. For a simultaneous degree deduction multiply the bound by q and subtract 2pu at this root, where p/q in this formula alone denotes the coefficient of the uncovered degrees in the remaining group budget. Older code uses p=0 and q=1. Maximize over the permitted outer terminal widths from the rectangles, and then for each root over u between j and its upper bound. The latter expression is convex in u, so the endpoints suffice. A recurrence adds roots with a cumulative budget for j. For m=1 use the terminal pivot matching above with the exact value of u and charge as many rich supports as profitable. Finally add the pivot charge and round down after division.

## Singleton savings when the ordinary union is the board

The following two estimates assume o=0. Put b=Q−1−r and B=Q−1−s. When the downset has upper size H satisfying 0<H≤bB, enlarge it to exactly H. Use shifted indices k=i−r, l=j−s. The heights h₁,…,h_W are positive nonincreasing and vanish afterwards. Write V=h₁, so WV≥H and W+V≤H+1.

For this part a singleton is an assigned row using just one private position outside the consecutive section of its group. Suppose the position is on the right, hence at distance at least Q from p. There are two possibilities.

* If the section has no term after y=p+j, the entire right trace is {y,w} where w is the private position. The section must extend to the left, so 2i+j<A. Call such a singleton ordinary in this section only.
* Otherwise its right private position is the midpoint between y and y+g, with g=i+j. This needs i+j even and i+2j<T. There is at most one such singleton per group.

At a fixed gap g at most one group can have two or more ordinary right singletons. For distinct groups at that gap the sections on the left are disjoint by their distinct residues. Also their y coordinates are distinct and below Q in distance. The singleton traces must intersect and can do so only at a common private position w. If a group has two choices for w, no other group at the gap can have even one. Reflect the same observation on the left.

If R_i right positions are available in the group, charge R_i plus the number of its right singletons in twice-row units. Do the same on the left. This covers every row using at least two positions as well as those using just one. Equivalently, subtract half the number of positions that cannot be singleton slots from the original raw count.

For the right private positions the nondecreasing sequence R_{r+1},…,R_{r+b} has a decomposition into terminal layers, one for each positive height of the degree sequence. A layer beginning at k consumes b+1−k units of degree budget. If k≤W and v=h_k, the number a of groups in this layer satisfies

    a ≤ min(H−(k−1)v,(W−k+1)v),       v≤min(B,floor((H−W+k)/k)).

Groups at shifted first coordinate at least f=floor((A−2r−s)/2) are high, as the required left extension for an ordinary right singleton is impossible for every j>s. The high count in a layer is at least

    L = max(0,a−max(0,f−k)v,W−max(f,k)+1).

All the following net upper bounds are nondecreasing in a, allowing substitution of its upper bound.

### First implementation

In [hush71.py](hush71.py), the first layer allows all a singleton slots. Each layer after that disallows at least L slots because high groups can use at most one. For k<f set w=min(f−1,W). In each low gap class exclude all groups except the one with largest first coordinate from selection as a group with at least two ordinary right singletons. This works as an upper bound on total singletons because degrees R_i are nondecreasing. To be precise, the mandatory loss in each low group if excluded is at least

    max(0,R_i−1−[2(T−R_i)≤i+3j]).

This number is nondecreasing with i among groups of a fixed gap, as noted next. When R_i increases by at least one the indicator can increase by at most one. When it stays constant, i+3j decreases. Thus ignoring the last group in the low class gives a valid bound even if a different group actually has many choices. Each low group with the successor (i+1,j−1) also in the low part can therefore be charged. On a layer beginning at k the successor count is at least

    Σ_{h=k}^{w−1} (h_{h+1}−1) = a−v−actual_high−(w−k).

The total of high groups and these chargeable low groups is at least E=max(L,a−v−(w−k)). For k≥f use E=L. From the third layer onward disallow at least E slots.

On the second layer charge low groups only when the midpoint indicator certainly vanishes. For a potential predecessor with shifted first coordinate at most w−1 the degree is at most d=floor(D/(b−w+2)), using any overall degree budget D for this side. Thus the indicator vanishes for

    l ≤ floor((2(T−d)−(w−1)−r−3s−1)/3).

Let h be the number of positive indices l≥2 up to this bound. In the successor argument the counted l in each column are consecutive starting at two, with at most v−1 choices. So at least a fraction α=min(1,h/(v−1)) of these predecessors work, taking zero if v=1. Including the high groups, disallow L+α(E−L) slots or more. The code scales row counts by eight and floors the deduction. This completes the three layer bounds in slices for o=0, the only setting used.

### Refined implementation

In [hush79.py](hush79.py) again write w=min(f−1,W). If k<f then the ordinary right singletons on this layer use gaps in

    [k+r+s+1, min(A−r−k−1, w+r+v+s)].

Let G be the number of integers in this range. At most G groups can have two or more such singletons. In high groups allow one singleton on the first layer when a midpoint is possible, with none on further layers. In low groups allow one arbitrary singleton on the first layer, one extra on the second layer if a midpoint is possible, and remaining singleton slots only in groups with two or more ordinary choices.

For every shifted first coordinate h≥k a potential midpoint slot must have i=h+r, and

    s<j≤s+min(v,floor(H/h)),
    i+j even,        i+2j<T,
    i+3j≥2 max(Q,T−floor(D/(b+1−h))).

Here D is again the overall degree allowance. Count all such cells, even beyond W, separately in the high and low parts to give U₁,U₂. Thus in the first layer disallow at least max(0,L−U₁) slots, in the second layer at least max(L,a−G−U₂), and in each further layer at least max(L,a−G). For k≥f disallow all slots after the first layer. The table now uses twice-row units.

### Evaluating the layer prices

At each width W tabulate the largest allowed contribution for each possible layer length, maximizing also over v. Combine any first and second layer, possibly empty, then add arbitrary further layers by unbounded integer packing. Ignoring all further ordering restrictions can only increase the estimate. Take cumulative maxima over the degree budget.

Write D=z−U and let d be D less the actual sum of the uncovered degrees of selected strip positions. These degrees are disjoint. A lower bound for d follows by subtracting r floor(z/(A−r))+s floor(z/(T−s)), clipped at zero. For each d split that allowance between both sides. Combine their tables with widths satisfying WV≥H and W+V≤H+1 to give an upper count c. With b₀=min(b,B), the saving in b₀-scaled units beyond the earlier raw average is at least Hd−b₀c. Take the minimum of that expression over all possibilities and use zero if negative. This is allowance. With no strip degree deduction use only d=D.

For a shift by k of the left cutoff with t=s−j₀, the original-square groups now have bound H=P−kt. They use the ordinary allowance argument with s replaced by j₀. The kt forced extra groups can be bounded individually. At extra group (i,y) write R_i=T−Q+x and maximize over 0≤x<Q−y with

    (A−i)x + (Q−y−x) S_y ≤ z−U.

This follows by the same rectangles as before. Add S_y and the full R_i or its earlier midpoint bound if 2i+y≥A. This gives fee2.

## Five or more terms

[edge80.py](edge80.py) is restricted to o=0 and measured size at least five. Use the same root order, terminal width u and distance check as in the interior strip proof. For an aligned row every unspanned pair is across c. The three-charge classification in [onepair.md](onepair.md) shows that there are at least three unspanned pairs except for at most one row per slot d,−2d or d,−3d. Indeed the other assignments require an unspanned pair on one side of c. This also excludes the fractional case. There is no one-pair exception with terms on both sides. Count each signed slot only if it crosses p and the forced rectangle has area at most z. Apply this price at the pivot too, retaining the doubling alternative.

Consider the unaligned rows. Write N for the number of negative terms and a for the step there if N>0. If two consecutive positive terms are terminal, they give an unspanned terminal pair. When N>0 at least one of these two terms also gives an unspanned pair with −a. Otherwise both are multiples of a with intervening multiples present up to the larger, forcing their gap a. The initial positive term must then be a, a contradiction. For N=0 there are at least four positive terms with the second and all later ones terminal. This gives at least two unspanned terminal pairs. Thus each such row costs three units when an uncovered pair across c pays one and an unspanned terminal pair pays two.

The remaining unaligned rows have positive terms v,y with v nonterminal, y terminal, y≠2v and N≥2. As 2a is available, y>a by the distance condition. If v≠a then −a gives unspanned pairs with both v,y. The term −2a gives another such pair. Its only possible step for spanning a positive term apart from a is 2a. Step a cannot reach either positive term since a itself is absent on the right, and step 2a cannot reach both unless v=2a and y=4a.

When v=a, the pairs between y and −a,−2a are unspanned. If N≥3 the next −3a provides a third unless y=3a, since a progression through −3a and zero has step a or 3a in this row. Allow one exception per y for this last possibility, by privacy of v,y. For N=2 the outside petals {−2a,−a,a} at fixed y are disjoint, as all three pairs with y are unspanned. Each such a has 2a≤A−i−1, and at most four y can support more than four petals each. An avoider of c of size at most four must contain every such y.

Consequently the extra terms beyond the z uncovered pairs at a noncentral root in three-row units are bounded by the slot exceptions, 2 binom(u,2), and

    u + 4(u−j) + j max(4,floor((A−1−i)/2)),   j=min(u,4).

Subtract the current and earlier root exclusions as before. An additional slope deduction p/q now contributes −3pu in q-scaled units. The function bill converts this three-row bound to the common two-row scale by multiplying by two and dividing by three, rounding down.

## Tighter exterior support counts

[petals82.py](petals82.py) keeps the arbitrary interior trace proof and alters only the number many of short uniform rows. After setting aside the multiply rooted rows there are only v'=v−M+1 interior points other than the selected roots. Use this in every disjoint-petal count.

For the cases with a rich singleton or with at least two rich reflected supports and no rich singleton, let y be their common exterior position. At most q=min(M,floor(o/2)) selected roots admit a reflected partner with y, by the parity argument in the repeated short row proof. Uniform short rows using y therefore number at most

    C=q v'+(M−q)floor(v'/2).

If no row omits y this suffices. Otherwise fix a short uniform row omitting y, with single selected root c. At most one root other than c has a reflected pair containing y and meeting its exterior support. Indeed that pair must use the unique possible opposite-side point in the support and its midpoint determines the root. At every other root different from c, all short uniform rows using y must meet the fixed row among its at most t−1 interior points outside c. Their petals are disjoint by privacy of their cross slots at y. Thus for the count using y take the smaller of C and 2v'+max(0,M−2)(t−1). Add the previous separate bound for nonrich supports avoiding y, which was t(o+floor(o/2)−1) or 4t respectively. Maximize with the case that no row omits y. All other steps of the count are unchanged.

## Exterior points in the interior prices

[edge84.py](edge84.py), used by [balcony85.py](balcony85.py), keeps the nearest-strip assignment and allows o>0. Countable unspanned pairs at a root c=p−i are the ones involving an exterior term and the ones across c in J. There are at most

    o(n−2−l)−binom(o,2)+z

before removing uncovered pairs incident to this root and previous roots as above, where l is the number of earlier roots. A row with a single unspanned pair costs one additional unit as bounded by few with the actual exterior o and zero terminal width as explained below. Every pair on the negative interior arm is spanned by its own ordinary trace. A positive interior pair unspanned through c requires its farther point to be terminal. At the pivot there is no such exception and the indicated total plus few suffices for twice the row count.

For other roots write u for the terminal width and let M=max(A−1−i,T−1+i)+o. Check

    2 min(A−i,T+i−u)>M,     2o<T+i.

As before, rows with unspanned terminal pairs use two units per such pair. For any other row with an uncharged unspanned pair the positive interior trace has exactly two terms v,y, with v nonterminal, y terminal, y≠2v. The second term of an unaligned trace is terminal and a third would give an unspanned terminal pair with the second. In particular there cannot be a row with just one unspanned pair and that pair uncharged. Indeed its positive-only private pair would have to be d,4d or d,6d with all intermediate terms of the classified shape also interior, contrary to the positive trace being a progression. This also shows why few needs only the terms for private pairs involving an exterior point or crossing the pivot in J.

If there are two or more negative interior terms, two countable pairs across c are unspanned, exactly as in the interior calculation. If there is one negative interior term −a, the same is true unless a=v or a=y. In those two cases one countable pair is already unspanned, and any exterior term forces another. In fact a progression joining y to an exterior term through c needs step y. A smaller step would require y=2v by the two positive interior terms. The bound 2y>M implies the exterior term can only be −y. When a=y this is already an interior position. When a=v, joining v and −y through zero would force all steps of size v through −y. This needs y≥3v since y≠2v, and then the intervening −2v, if present, is a different exterior term, itself unable to span y.

If there are no negative interior terms, at most one exterior term can span y through c, namely −y. To span v a negative exterior term must be −v, since the step must be v and a second negative exterior multiple cannot fit by the distance test. A positive exterior term spanning v must be 2v. A further multiple would require 2v already exterior as y≠2v, contrary to 2o<T+i. The negative and positive possibilities for v cannot both occur since 2(A−i)>M. Thus two or more exterior terms supply at least two unspanned pairs involving v or y. With only one exterior term the row needs a supplement only if it has one of the following forms, including the earlier one-negative, no-exterior case.

    {−v,0,v,y},     {−y,0,v,y},     {0,v,y,2v} with 2v exterior.

Each needs at most one unit beyond its countable unspanned pairs. Each has size four. For fixed y the choices of v are distinct by privacy of v,y. Outside c and the nominal support {c−y,c+y}, the petals remain disjoint. The new possible term 2v in the third form is positive and exterior, so it cannot be another row's nonterminal v. Hence the same rich count, terminal bounds and dynamic program of the interior strip price apply. A support endpoint beyond the board is harmless. For measured size at least five none of the three forms occur.

The layer code [hush84ref.py](hush84ref.py) also admits exterior terms. First pay all rows with an exterior private term using o slots per group. Among the rest a singleton using an interior position has all exterior terms on its consecutive section. The previous midpoint test is unchanged if the next section term on the right is in J. When the section does not extend on the right, the bound for the required left extension becomes 2i+j<A+o. Replace A with A+o in f and G of the refined layer calculation. In the remaining case the first right extension lies in the exterior, which requires

    T≤i+2j<T+o.

At each layer count all potential cells with this property, using the same indices s<j≤s+min(v,floor(H/h)) as for the midpoint at shifted first coordinate h≥k. Let their count be F. Allow all singleton positions on these cells by decreasing L to max(0,L−F) and increasing G by F. When k≥f the only singleton positions beyond the first layer are on such cells. This gives the revised allowance.

## Branch scope and regular allowance

Only use the drivers up to balcony85 for k=h=4 on branch 1. For branches 2 and 3 use [balcony87.py](balcony87.py) or newer. These invoke the earlier estimator through last51 in [fern63.py](../../independent/next279/fjord/algebra/fern63.py), with zero extra reserve lb. Branch 3 is the branch-2 alternative with the pair flag. The early code in fern63 giving credit for a difference of two step-two allowances does not apply for h=k when L=k+1.

Write L for the measured lower size, four on branch 1 and five on branches 2 and 3. At each step d≥2, let

    m_d=ceil(n/d),   M(v,L)=sum_{j=L}^v min(j,v+1−j),
    Δ_d=M(m_d,L)−number of actual regular members at step d of size at least L.

Each Δ_d is nonnegative by the intersecting interval bound on a residue grid. In the k=h=4 calculations each is also unused regular allowance, so one may bound the measured crooked count less the sum of the Δ_d. In the branch-2 alternatives the budget counts all size-four members separately, leaving M(m_d,5). In branch 1 the short count of progressions through the two prescribed positions is at most both their short bound and the maximum number of triples through a pivot, the latter M(m_d,3)−M(m_d,4). This explains why the clipped short allowance in regloss is independent of losses among the longer progressions in this case. The same holds in the alternative using gain less one, which keeps only the long allowance in the relevant subcase. The separate rawcost test there keeps its earlier justification and needs no protected-pair credit.

## Three-unit slot count for length at least five

For [slots87.py](slots87.py), use the per-root slot budget W from [cloud56.md](../../independent/next279/fjord/algebra/cloud56.md). The three-charge proof in [onepair.md](onepair.md) gives three times the row count at most W plus the number of available signed slots

    (d,−2d), (d,−3d), (d,4d), (d,6d), (d,6d).

The second copy of the last slot covers the extra unit for the one-pair case. A pair is available only when both endpoints can lie on the board, allowing all o exterior positions at either end for testing. It must involve an exterior point or a terminal point, or it must straddle the pivot and force a rectangle of at most z uncovered cells. For a left root the right terminal points lie strictly to the right of the pivot. For the exceptional assignment of the private pair (2d,3d) to (d,6d), the first pair is on the same side of the root and needs a terminal or exterior endpoint, which also puts 6d in that tail. In this assignment 6d is on the board since the row contains it.

Enumerate upper terminal widths as before and maximize independently over each actual root width u. In q-scaled units deduct 3pu for the simultaneous degree correction with coefficient p/q. Convert to the doubled units by multiplying by two and dividing by three, rounding down.

## Protected pairs on two residue grids

[edge89.py](edge89.py) uses the same charges as edge84 and enumerates X,Y as the true terminal widths of the outermost roots. They are subject to the previous projected rectangle restrictions. The term save in [guard89.py](guard89.py) gives a deduction of at least

    save−2(Δ₂+Δ₃)

from doubled root prices. The strip here includes the pivot, hence consists of all coordinates p−r through p+s. We describe the two-credit version for a single step d first.

All actual step-d regular members of size at least L lie in one residue and contain a common point t there. If there are none, choose any residue and any t in its grid. Fix the split of o between the left and the right, and enumerate the residue. Let the grid have v positions. For each root in this residue, consider grid intervals of length at least L containing t whose two endpoints lie strictly outside the strip on opposite sides. Require one of the following conditions.

* At least one endpoint is exterior or in one of the two terminal tails of widths Y on the left and X on the right.
* The endpoint pair is in the forced corner, when such a corner is used.

These are slots in the original doubled budget. In fact a terminal position and an opposite endpoint beyond the entire strip form an uncovered pair by the defining terminal width, and neither endpoint is removed by any previous-root exclusion. Each actual grid interval from this list protects its endpoint pair at a chosen root because any other member containing all three positions has a progression intersection with it.

For the count let l,r' be the grid widths strictly before and after the strip. Let x,y and a,b be the two widths for the extended tails and the corner, clipped to these lists. Write f,g for the two exterior widths. At t in grid position i clip l,x,a to i and r',y,b to v+1−i. The function pairs in [guard86.py](guard86.py) counts intervals using a first list of u and a last list of w grid positions. Of uw pairs discard those with respective inward offsets summing to more than v−L. Inclusion and exclusion on the two rectangular limits gives the four triangular terms in the code. The quantity q is the union of the two tail events and the remaining part of the corner, by this count. Let h_i be the shortfall of all length-at-least-L intervals through i from M(v,L), and put B=M(m_d,L)−M(v,L). At least q+B+h_i−Δ_d of these intervals occur. Minimization gives the number one less Δ_d as a lower bound on the number of protected slots at each chosen root.

For a single chosen root one may also mark one extra slot at some of these intervals. For a right exterior endpoint and a left endpoint among the first r'−g positions, use the pair of this exterior point and the position of the same index among the r'−g nonexterior grid positions strictly after the strip. The latter point is inside the interval. This is an injective assignment with both positions on the right. Reflect this rule for a left exterior endpoint using l−f. When both rules apply choose just one. Their union is extra, counting only intervals containing t and meeting the length test. Thus the quantity double given by

    2B + min_i (2h_i + q + extra)

less 2Δ_d is a lower bound on the number protected at one chosen root. If using two roots on this residue, take instead twice the one bound. A step having some residue with no strip root may be discarded completely.

Apply the calculation jointly to steps two and three. For c and e chosen roots on the respective residues, each number one or two, one can arrange overlap of exactly

    max(0,c+e−size of the union of the two eligible root lists).

Indeed choose the available exclusive roots first, then disjoint portions of the common list until overlap is necessary. At a shared root duplicate protected slots have both positions in its residue modulo six. The function duplicate counts the crossing possibilities on this grid without the length or pivot constraints. If both steps use a single root, include also every same-side pair beyond the strip with the farther endpoint exterior, given by the two triangular differences in more. Subtract this upper count per shared root. Maximize over the choices of one or two roots, allowing either step alone, then minimize over both residues and the exterior split. This proves the claimed deduction. For the four-unit prices below the same argument applies because every protected slot has weight at least one.

## Exterior singleton counts

Consider the groups remaining after the strip assignment. At a fixed gap g their consecutive sections have distinct residues. An exterior singleton means a row having exactly one private label outside its section, in the exterior. For each exterior position y, choose a member omitting y of size at most four, available since h=4. All exterior singletons using y must meet that member in their section. Thus at this gap at most four groups can use y, once each.

For shifted positive coordinates u=i−r and v=j−s, write m=r+s, t=u+v=g−m. A used group satisfies uv≤H. In particular when t²>4H there are at most

    2 floor((t−ceil(sqrt(t²−4H)))/2)

such groups, by the two roots of u(t−u)=H. Take also the limits t−1 and four per y. Sum over t from two through x+1, where x is the upper bound on the number of consecutive possible gaps from cloud56. Call this sum C. The count of exterior singletons is at most oC.

The earlier tail bound for all rows using only exterior private labels applies with

    P=max(ceil(o/2), 2+floor((o−2)/(m+3)))

for o≥3 because the least possible gap m+2 occurs at only one group. For o=2 take P=1. Indeed if two groups of the same gap used both labels as private singleton choices, neither could use either exterior position in its section. Rows choosing different private labels would then be disjoint. This gives bounds oH and ox+(H−x)P. Also twice the count is at most oH+oC by counting private positions, since nonsingletons use at least two. For o=1 use min(H,C).

For simultaneous use with the interior layers count private positions plus singletons on both parts in doubled units. In particular the exterior contribution in ordinary units can be rounded up from half of oH plus the singleton bound inside the numerator. This covers mixed rows using a position of each kind, and explains half in [balcony91.py](balcony91.py).

For L≥5, [hush91ref.py](hush91ref.py) improves the layer test. An ordinary interior singleton on the right with no section extension there needs two section extensions on the left. Consequently 3i+2j<A+o. Replace f by floor((A+o−3r−2s)/3) and the upper gap bound A+o−r−k−1 by floor((A+o−r−k−1)/2). The midpoint and first exterior extension alternatives are unchanged.

## Four-unit prices with a common effective interval

[weight92.py](weight92.py) first removes the terminal strips X,Y as in the proof for petals67. In the following paragraph all letters refer to the adjusted interval I and its exterior. Every root c is covered with every point in I. Let d be the minimum distance from any selected root to the first position beyond either end of I, and require

    d>2M,    2d>largest possible distance from a root to a board endpoint,    2o<d,

where M is the number of selected roots. Use the standard order of roots. At the root with i earlier roots set v=|I|−1−i. Pay four units for each of its assigned rows. The basic supplies on unspanned pairs off c are as follows.

* Two units for each interior pair, with at most z such pairs since they must be uncovered.
* One unit for each cross pair, with at most ov since earlier roots are excluded.
* Three units for each exterior pair, with at most binom(o,2).

An unspanned pair in the trace P of the row on I remains unspanned in the row. A witnessing progression in the full row would restrict to one on I. When P is crooked with at least four terms, it gives at least two interior pairs, except for the one-pair cases. By coverage both one-sided traces with c are progressions. The only one-pair case still possible is d'·{0,1,2,−2} about c. Supply an extra two units once for each possible signed slot d',−2d' in I, with both points at offsets ±2d' on the board. This slot must straddle p and force a rectangle of size at most z.

If P is a crooked triple, its noncentral points a,b in coordinates about c lie on opposite sides and form an unspanned pair. Each has at most one exterior point with which it can be spanned through c. For example, a progression through a and zero must have step |a| since there is no intervening point. On the opposite side the first term −a cannot be an interior point of the row as the triple is crooked. If −a is exterior, a second multiple would fall outside the board. On the same side, 2a would have to be exterior and then no further multiple can fit by 2o<d. The two possibilities are mutually exclusive by the distance condition. Thus two or more exterior points supply at least two unspanned cross pairs. For a single exterior point y, if it spans with both a,b, the row is the four-term one-pair case already paid. If it spans with just b, put its deficit of one unit at the support {y,b}, where b=−y or b=y/2. With neither spanned there is no deficit.

For a fixed such support the distinct remaining points a use distinct private pairs at y. Also the number of choices of a is at most z divided by the depth of b in I measured from its outer endpoint including b. Indeed every uncovered pair between b and a forces that many uncovered pairs at a, and the resulting lists are disjoint.

For a progression trace P use the earlier petals67 argument with t=4. In the presence of an unspanned exterior pair the base charges suffice, since the row supplies either a cross pair or another exterior pair. When all exterior pairs are spanned, the nonuniform rows need only the supplement layer. For uniform rows all cross pairs are private. Positive deficit occurs only in the following cases.

* A singleton exterior support y with two or three other positions besides c in P. Its deficit is two or one respectively. At most floor(v/2) such rows occur at y.
* Two reflected exterior positions with just one other position besides c in P. Charge the deficit as one at each exterior label. At most v such rows occur for that support.

Together with the exceptional three-term traces these are the short support classes. The listed deficits incident to one exterior label total at most v by the corresponding unspanned cross pairs. For a fixed support all petals outside that support and the root are disjoint. No support contains a selected root, by d>2M and the possible half distances. Every row in a short class has size at most five and at most four positions in I.

A support is rich when at least five of these rows occur there. Rich supports at distinct roots must intersect. In fact a row at a later root avoiding the earlier support could not hit five disjoint petals in I. For each root choose one rich representative if one exists, otherwise the empty mask. The function scopes enumerates all such choices that intersect pairwise on the nonempty masks. When the mask at a root is empty, cap each support class there at four. If the class at i has support disjoint from the representative R at another root j, each row of the class must hit the support or the root at j. Its petal must therefore use a position from R in I, or that root when i is earlier than j. Cap its size by

    |R ∩ I| + [i earlier than j].

Here R has at most one interior point. The cap follows from disjoint petals within the class. Sum the permitted costs by exterior position subject to the limit v. Maximize over the choices and the exterior split.

This proves total in weight92. The function bill maximizes over the original terminal cuts. At fixed cuts one can still use the earlier petals82 estimate. Alternatively deduct save from the four-unit price, since the protected crossing pairs either have an endpoint in the new exterior or are unavailable uncovered slots in the residual interior. The same-side marked pairs have an original exterior endpoint. Divide the resulting price in q-scaled units by two with downward rounding, and deduct 2p(X+Y) for the degree correction. The full sum of the strip degrees is at least X+Y.

## Simultaneous exterior positions at a given gap

[profit96.py](profit96.py) strengthens half. For a fixed gap and group i let S_i be the set of exterior singleton choices and M_i the exterior labels unused as a private position by any row of this group. Its exterior contribution in doubled units is at most

    o + P_i,      P_i=|S_i|−|M_i|.

Indeed each private position is used at most once, and a singleton adds exactly one more. Only positive P_i need be retained. For distinct groups i,j of this gap, choose any y in S_i outside M_j and any z' in S_j outside M_i. Necessarily y=z'. The sections have different residues, and a private label of any member in a group cannot belong to the section of a different member of the same group. Thus neither selected label can occur on the opposite section.

If both positive contributions, in decreasing order a≥b, exceed the alternative a=b=1, then a+2b≤o. Indeed if both set differences above are nonempty they have size one each, giving a+b≤2. Otherwise one singleton list lies in the other's unused positions. The group whose unused positions contain the list has contribution at most o minus twice the size of that list. This gives a+2b≤o or 2a+b≤o, either sufficient. Hence among m groups the total positive contribution is at most

    F(m)=max(o, m, max_{2≤a≤o} (a+(m−1)min(a,floor((o−a)/2)))).

This is a nondecreasing convex function of m≥1, with F(1)=o. Pad the actual groups to their generated downset. If it uses x nonempty diagonals, their populations begin at one and can increase by at most one at each step. A diagonal of u cells forces at least u−1 on the preceding diagonal by shifting a positive coordinate down by one. For a peak t the list therefore contains each population 1 through t, so at most H−x−binom(t,2) extra cells can be used on the other x−t diagonals besides one per diagonal. For a convex nondecreasing function one maximizes the sum under this relaxation by filling diagonals to t in turn, with at most one intermediate population. The code checks all possible x,t up to the prior bounds and clips the extra budget to capacity. Using oH for the constant part is safe even when the generated downset is smaller.

## Root-dependent intervals

[weight98.py](weight98.py) uses a different effective interval at each root. For a left root p−i delete only its own right terminal width u_i, and reflect at a right root p+j with left terminal width v_j. Keep J at p. Enumerate the nondecreasing lists u and v up to their final widths X,Y. Put E=sum u+sum v. The disjoint strip degrees and the two rectangles extending away from the strips require

    E+X(A−1−r)+Y(T−1−s)−XY ≤ z,
    E+X(Q−1−r)+Y(Q−1−s)+U ≤ z   when the corner is forced.

In the second test only extensions up to Q−1 count. They do not meet one another in the covered square and avoid the corner. The terminal widths satisfy X≤T−Q and Y≤A−Q at that cut. Independently one may always replace z after fixing A,T,Q by at most (A−1)(T−1)−(Q−1)², since coordinates zero and the initial square are covered.

For the left root use residual interior capacity

    z_i=z−(A−i)u_i−sum of v_j for earlier right roots.

Its deleted columns account for the first subtraction. Earlier right roots are outside these columns, and their uncovered pairs cannot occur in the assigned rows. Earlier left-root exclusions need no further subtraction. Reflect for right roots. This z_i also suffices in the rectangle and partner tests. Indeed both endpoints of a retained pair avoid earlier roots. Extending its endpoints outwards cannot reach earlier roots on the opposite arm. At a right root the same statement holds with earlier left roots in the subtraction.

Apply the four-unit calculation separately to these intervals, retaining the same original exterior split. For the representative test at roots i,j replace |R ∩ I| by the actual number in the interval of i. If i is earlier, a row there can hit at most four petals at j without meeting its root or support, since its own root is absent from all those rows. Consequently rich representatives at different roots still intersect. Otherwise every one of at least five disjoint earlier petals would have to hit the later root or one of its at most two support points.

When i is later, a five-point row might lie entirely in the earlier effective interval. This is possible only for the singleton support with three other petal positions and deficit one. If its singleton is not in the earlier interval no exception occurs. Otherwise allow three more such rows beyond the direct intersection count. Among the earlier rich rows pick one missing the later root and singleton, possible by disjoint petals. With the representatives disjoint and no earlier root permitted, every exceptional row must hit the selected earlier petal in its own petal. That fixed petal has at most three points. This proves the extra allowance in short. The intermediate prototypes weight94 through weight96 are unnecessary for the replays.

[guard98.py](guard98.py) gives another protected deduction, used as an alternative to guard89. Use a single root on a single active residue and its true effective exterior. For the same eligible q crossing intervals let C be the number with at least one effective exterior endpoint and D the number with two. Since each effective exterior position belongs to the larger extended tails used for eligibility, all these intervals were counted in q. Their total weighted credit is

    2q−C+2D.

This gives two to an interior pair, one to a cross pair and three to an exterior pair. Add extra as in guard89 with f,g now counting the effective exterior. The assigned slot has one endpoint in each part. This costs at most four credits per actual interval, so replace 2B and 2h_i in double by 4B and 4h_i and use the weighted numerator above. For each residue choose the best root, minimize over residues, and take the best of the resulting step bounds. This deduction can be used at fixed exterior split instead of save. In the final four-unit bill subtract the entire degree correction 2pE after conversion to doubled units.

As an independent alternative, when z<min(A−r,T−s) all root terminal widths vanish. One can use weight92.total without any protected credit on an initial segment of selected roots and the old cloud56 doubled estimates on the remaining roots, counting the same earlier exclusions. This lets the distance test be applied only to the shorter initial segment.

## Additional protected charges and central progressions

[weight99.py](weight99.py) and [weight100.py](weight100.py) allow some roots to fail the four-unit distance test. At those roots use exactly twice the original W+few bound so each protected pair pays two units. On the remaining roots use the previous representative calculation in their induced order, still excluding all earlier roots. The term dry keeps these assignments before protected deductions.

[guard99.py](guard99.py) applies the double construction from guard89 to each of at most two eligible roots per step two and three, allowing four times the regular shortfall per step. Subtract both the possible crossing and same-side duplicates for each shared root. In [guard100.py](guard100.py) also count a second unit for a crossing pair in the forced corner that has neither endpoint in either extended tail. It is in the effective interior at every root. Its interval was ineligible for the same-side extra, hence still costs at most two units at this root. Deduct a second duplicate unit on exactly that part of the intersection count. Either construction can be compared with guard98 when all roots meet the distance test.

Call a step d active here if an actual step-d progression of length at least L lies inside

    C = [p−Q+1,p+Q−1].

If it is inactive, [active99.py](active99.py) computes a lower bound on Δ_d. For each possible original exterior split, grid residue and pivot i take the count of long grid intervals containing i and subtract the count of such intervals within C. The latter is zero when i lies outside C. For a grid of v positions this count before removal is M(v,L)−pen(v,L)[i] in zero-based indexing. Subtract the largest remaining count from M(m_d,L).

In the active case every row in a nearest group meets the active progression in its consecutive section. In fact every private position is outside C by coverage of the square. If d divides the gap g=i+j, the anchors and whole section are in a single residue modulo d. Consequently p−i has to lie in the active residue. At d=2 this alone removes at least

    max(0, ceil((H−c)/4))

from the bound H on occupied groups. To see this write a=Q−1−r and b=Q−1−s. In the shifted rectangle at most the first row or first column in each direction lies before the first forbidden parity in that direction. This exempts at most c=a+b−1 positions when r,s have the same parity, or c=max(a,b) when their parities differ. Partition the remainder into two-by-two rectangles, truncated at the edges, beginning at a forbidden position in both coordinates. Every rectangle used by the generated downset contains its forbidden first cell. This proves the bound for actual downset size and hence also H by monotonicity.

[active101.py](active101.py) takes the filters at two and three together and optionally five. For each choice of active residues set f(i,j) to one for a permitted shifted cell, zero otherwise. The dynamic program best computes the largest sum of f over downsets of area at most H. Process rows in reverse. With width bound j and remaining area u take the larger of the value at bound j−1 and the f-prefix of width j plus the next-row value at bound j and area u−j. At row i width j requires ij≤H and leaves u≤H−(i−1)j, as all earlier rows have width at least j. Excessive upper bounds on the following row are clipped to its maximal possible width. Take the largest answer over residues.

If only x occupied groups are possible, use ox instead of oH for occupied exterior slots in half. The positive surplus can still be bounded by the former estimates from the full downset, or by ox itself. Use dry when charging absence of step two or three, hence no double use of Δ. When charging absence of step five one may retain the previous protected deductions if the number of roots is less than five, since all these deductions then use steps below five. Otherwise use dry.

## Replaying the checks

The Python layer and downset implementations are sufficient. To use the optional C++ arithmetic accelerators in [hush84.cpp](hush84.cpp) and [hush91.cpp](hush91.cpp), run from this directory

    sh make84.sh
    sh make91.sh
    python3 -I -B hush84.py --audit84
    python3 -I -B hush91.py --audit84

Each deterministic comparison covers 350 layer cases and 80 endpoint cases. On these boards the square width is at most 35 and its shifted sides at most 34. The dynamic-program scratch storage uses two tables of 37 by 1300 signed integers. For the endpoint calculation H≤34². The layer calculation checks D<1300. All relevant products of these small area, width and count bounds fit signed 32-bit arithmetic. Integer division in half rounds negative values down. In the length-five high cutoff a possible nonpositive quotient rounded toward zero and one rounded down give identical tests against positive indices. The compiled combination of the layer tables first takes the pointwise maximum over compatible opposite widths, which commutes with the degree-split maximum. Omit --fast84 to use the Python reference functions throughout. Using --audit84 in its place checks both on the inputs actually used.

The case code 41 means h=4, branch one. The alternatives 42 and 43 are measured starting at five terms, respectively without and with the pair flag. The strict sweeps below use the same fixed n,k,h instance of the earlier verifier and differ only in extra upper estimates for the measured crooked count.

    python3 -I -B balcony91.py 61 4 43 --fast84
    python3 -I -B balcony92.py 62 4 41 --fast84

The captured logs are [balcony91-61-43.log](balcony91-61-43.log) and [balcony92-62-41.log](balcony92-62-41.log).

## Five-term wrapper when h exceeds four

[railing103.py](railing103.py) exposes apply(B,G,X,goal) for the branch-two alternatives k=4<h and L=5. It uses the supplied long-regular allowance without extra credit from short regulars. In particular it does not require h=4. The limit of four singleton rows per exterior point and gap is dropped. Instead the trivial limit t−1 is retained alongside the downset limits. No nonpivot charge requiring a size-four avoider is used. In edge89 at L=5 all the rich exceptions being counted have size four and do not arise. The script replaces the interior estimate based on edge77 and edge80 by the same size-five estimate from edge89 and the slot counts.

The improvement in [slots103.py](slots103.py) uses the three-unit count from slots87 with exact terminal widths. For one root at distance i on a side with k roots and t opposite roots, let u be its degree. At every later root one may deduct u from its W count. Indeed all uncovered edges incident to previously assigned roots cannot be used. For a current left root p−j, the subtracted rectangle of (A−j) times its own degree can contain none of them. Earlier left roots are strictly closer to p. Earlier right roots lie within the covered square and thus outside the deleted columns. Reflect at a right root. Distinct root edge lists do not overlap because the strip is covered. So charge this deduction at its source root by subtracting

    (k−i + max(0,t−i+1−d))u,

where d=0 on the left and d=1 on the right. This is in the same units as W.

The side recurrence enumerates nondecreasing degrees bounded by the individual rectangle inequalities, storing the final degree and sum of degrees as the state. At a fixed final degree for the new root, only earlier final degrees no larger are allowed, so the running maxima over earlier final degrees give the desired transitions. Keep negative contributions where necessary. Combining both sides uses the two inequalities for E in the root-dependent interval section. This gives dry after scaling to doubled units. To get the price using protected slots, one can either apply guard89 or take up to three roots on each active residue at steps two and three and protect the crossing pair at each. The latter estimate uses only the one bound per root and subtracts the duplicate count on shared roots. The possibly doubled corner count from guard100 only makes that subtraction larger. Neither estimate uses more than three times the relevant grid shortfall in three-unit counting.

## Refinements to the projection and its implementation

[proj104.py](proj104.py) uses an additional necessary condition in the same active-step argument. The d-residue of the selected progression must occur in the full extension of the group's gap progression within C. In distance coordinates p−x this means testing all x congruent to i modulo i+j with −Q<x<Q. The function permitted builds that residue mask. It suffices to test each step separately, intersecting the resulting cell tests for each choice of active residues.

Write h' for the upper count of occupied cells produced by this projection and x₀ for the number of diagonals in the generated downset. Put x=min(h',x₀). The positive contributions at a gap are bounded by F applied to the number of actually occupied groups there. It is safe to consider x nonempty populations of sum at most h'. If there are fewer, split off individual cells from populations of size at least two to reach x, adding harmless dummy singletons if necessary. This cannot reduce the upper bound because the slopes of F do not exceed F(1)=o. No population exceeds x since each is bounded by both h' and the number of diagonals in the generated downset. The peak t is also subject to binom(t,2)≤H−x by the earlier diagonal argument. For each possible x use the largest such t capped at x. Fill the x entries to t as far as possible in turn under the budget h', which maximizes their sum of F by convexity. This proves credit. Take the minimum with the previous bounds.

The ordinary calculation in [weight104a.py](weight104a.py) uses the same common-interval choices as weight92, in the format of [weight104b.py](weight104b.py). For a common interval the extra three-row exception in the latter is impossible, as each exterior singleton lies outside all these intervals. A support contains at most one interior point. The Python calculation of the maximum remains short in weight100. The optional implementation in [support104.cpp](support104.cpp) enumerates the same masks as pairs of board indices with −1 for the absent second index. The decoded interior interval is half-open. The root count, exterior count and menu sizes in the code are checked on entry. At most seven roots, ten exterior positions and forty options per root are supported, each option having cost at most two and multiplicity at most 69. The per-root amounts outside the support enumeration are added in Python. One can omit --fast104 to use the reference version or use --auditsupport to compare both on every call.

    sh make104.sh
    python3 -I -B check104.py --auditsupport --fast84

The [comparison log](check104.log) records the tests on 220 randomly seeded examples of both charges. The same script compares the active cell filter and downset recurrence to direct enumeration on small rectangles.

## Projecting the degree layers

[proj105.py](proj105.py) uses the same active residues and absence tests. Fix one set of active residues. Write f for the resulting zero-one grid on a by b shifted coordinates and P(i,j) for its prefix sums on the first i rows and j columns. Let x be the upper bound on the number of permitted cells in the generated downset. For a right degree layer occupying the final t rows put i=a−t. If row i+1 in the generated downset has width v, then (i+1)v≤H. The number of occupied groups charged to this layer is at most

    min(H−iv, min(x,P(a,v))−P(i,v)).

In fact the preceding rectangle of size iv belongs to the downset and all later groups lie in the first v columns. Here x bounds all permitted positions in that downset, including unoccupied ones. Maximize over v and keep also the previous floor(tH/a) bound. Reflect on the left.

At most T−Q right degree layers and A−Q left degree layers occur because the square of width Q is covered. Combine the layer upper values under their degree costs t by integer packing, with the indicated count limits. When the limit is immaterial given the least positive cost, the ascending unbounded recurrence suffices. At any degree allowance d let the resulting cost be c(d). As for the earlier allowance calculation with b₀=min(a,b), take the minimum over d of

    Hd−b₀ c(d).

The possible values of d are between D and the nonnegative lower bound obtained by deducting r min(T−Q,floor(D/(Q−r))) + s min(A−Q,floor(D/(Q−s))) from D, where D=z−U. This follows by counting the disjoint extensions outside the corner forced by the terminal degrees. In the truncated case U=0 every such extension is also valid. If x=0 the orientation can be dropped in maximizing the total bound. At least one enumerated orientation has x positive for H>0, by choosing the residues meeting the first group. Its bound covers a situation with no groups, with the same root and degree ranges, since all its group costs are nonnegative.

## Measured size at least six

[railing106.py](railing106.py) and [slots106.py](slots106.py) use the same wrapper with a shorter slot list when L≥6. Consider the classification in [onepair.md](onepair.md). With at most two unspanned pairs, assign the row to a private same-side pair d,4d or d,6d, or to d,−2d with 4d also on the board. The extra single-pair slot d,6d remains necessary.

To see the shorter list, use units of the signed nearest step as in that proof. For one outside point and a two-sided initial segment, reflect so that the outside point y is positive. The pairs with both 1 and −1 are unspanned. Spanning with an available point at distance two forces y even, the next even integer past the end of the segment. The even coprimality argument there gives 4 or 6. For a one-sided segment it now contains 1 through at least 4. The outside point cannot be −3 since the pairs with 1,2,4 would all be unspanned. The fractional case 3/2 is also excluded using 1,2,4, since each of 2,4,8 in half units is coprime to 3. In both cases the required smaller common step is impossible. The negative possibility −2 has the required term 4. The remaining positive cases give the same-side slots by the earlier classification.

With two outside points, the initial segment is one-sided and contains 1,2,3. Each outside point has to span separately with 2 and with 3. Thus they both lie on the even grid and each is a multiple of three. Indeed the step to 2 is two, and the step to 3 cannot be a proper nonintegral divisor when the entire row is now integral. A negative point would require −2, and two positive points would have to be the next two even integers after the segment. Both alternatives are impossible.

Count same-side slots using multiples of 4 and 6 in the true exterior or a terminal interval, maximizing over the exterior split. For d,−2d check both endpoints and 4d against the board. If neither endpoint is in a tail the forced uncovered rectangle in the retained interval must fit the remaining uncovered budget. These are the tests in counts6.

## Stronger two-root-per-grid deduction

[weight107.py](weight107.py) removes from each residual capacity in weight104b the uncovered degrees of earlier roots on the same side as well. For a left root p−i these earlier rows are strictly closer to p, so their edges are outside the (A−i)u_i rectangle. All rectangle and partner tests remain valid since the actual pair's endpoints are farther out than the earlier strip positions.

In [guard107.py](guard107.py) a root used at only one of the two grid steps admits a stronger double charge. Keep q as the eligible crossing count. Test every possible pair f,g of effective exterior sizes on the grid, bounded by the extended tails. Effective exterior here is the ordinary exterior together with the current root's own deleted end of J. Let C count eligible crossings involving this exterior. The quantity

    2q−C+extra

is a valid two-unit credit. An interior crossing pays two, any other crossing at least one, and the latter interval may pay one further unit by the same-side rule using these true exterior widths. The original W+few estimate doubled for roots failing the distance test can also pay this amount. Minimize over f,g and the grid pivot, and use the larger of this deduction and the earlier double bound only at roots not shared by both grids. The shared roots still use the previous mark and duplicate estimates.

## Branch one with larger h

[railing108.py](railing108.py) removes the four-avoider restriction from the size-four calculation. In [axis108.py](axis108.py) and [out108.py](out108.py) the number of rich supports at a single root is trivially at most its terminal width. With a single nonpivot root allow every terminal position to be rich. Otherwise apply the earlier cross-intersection argument to the supports. If a root has at least three, the others have none. If a root has two there is at most one at all other roots combined. Thus one can use max(m,X,Y) when m≥3, but must account separately for the case m=2 discussed below. At the exterior groups use the trivial t−1 singleton limit of railing103. All additional budget corrections are external to apply.

Use the uniform cap max(m,X,Y,3), including when m=2. With terminal widths at most two the extra unit is unnecessary since the two distinct terminal choices at one root would be consecutive. A cross pair taking one point from each of their reflected supports would have half-integral midpoint. Keeping the extra unit avoids needing that observation.

## Matching for a single exterior label

[match109.py](match109.py) sharpens the four-unit supplement for a uniform short row with one exterior label y. Use coordinates centered at c. The two or three nonzero interior terms of its progression contain one of the pairs

    d,2d     or     −d,d.

In fact a progression with c at one end gives the first pair using signed d, and a progression with c in its interior gives the second. For fixed y these pairs are disjoint across rows by privacy of every cross pair with y. Discard pairs using unavailable or earlier positions. Also discard a proposed petal if −y belongs to it or if it contains every intermediate point of a progression of three or more terms from zero to y. Either case would span a pair with y. The number of gaps to test is at most one more than the petal size.

Assign the pair weight two for a possible three-term trace, one for a possible four-term trace if the shorter option is absent. These dominate the row deficits. For every odd t the vertices with absolute values t,2t,4t,… form a chain of levels with two signs at each. Only opposite signs at the same level and equal signs at successive levels can be paired. The four-state recurrence records the subset of signs already taken by a pair from the preceding level. Within a level choose a possible opposite-sign pair or any compatible subset of the two pairs to the next level. Their maximum total weight over all chains is score.

Replace the old singleton multiplicity bound in the doubled supplement by the ceiling of half this score if smaller. This is a bound on the price after multiplication by two. It can be used in conjunction with the other caps since those are independent bounds on the same price. In the representative enumeration, require a rich representative only if some rich class still has effective multiplicity at least five. If no such representative exists, the cap of four in that enumeration is already safe on every class, either by actual multiplicity or by the matching price. This argument is used in [weight109a.py](weight109a.py), [weight109b.py](weight109b.py) and [weight110.py](weight110.py). The last allows one more nonpivot root, for a total of at most seven selected roots.

## Five-term slot refinements

[slots111.py](slots111.py) uses the same availability test as slots106 with the extra five-term alternatives. Same-side exceptions still use d,4d or d,6d. The exceptional fractional assignment is included in the latter slots. For d,−3d it suffices to enumerate d with both 3d and −3d on the board. For d,−2d require 2d and either 3d or −4d as well.

Indeed with a two-sided initial segment and a single outside term, reflect so that this term is positive. As in the six-term proof it has to be the next even multiple past the positive end, and the coprime argument gives 4 or 6. For a one-sided segment and one outside term, the segment already contains 1,2,3 in signed units. With two outside terms the only new case has segment 0,1,2. Both terms are even and must be reached without gaps by the step-two run through zero and 2. The choices are {−4,−2}, {−2,4} and {4,6}. These obey exactly the stated restrictions. This also proves that no collisions are introduced in using the exceptional slots of onepair.md.

As an independent finite check, [checkslots111.py](checkslots111.py) tests the necessary slot alternatives over every subset of size at least five containing zero in [−8,8], by enumerating all possible progression steps through each pair. The [check log](checkslots111.log) records 64,839 tested rows. The proof above applies without a board-size cutoff.

## Successive central progression tests

[proj112.py](proj112.py) repeats the projection with smaller central windows. At a node one knows that for each retained triple (d,R,t) there is an actual regular step-d member of measured length in the window |x−p|<R, with all its points satisfying p−x congruent to t modulo d. All windows have R≤Q. In particular every assigned nearest-group member has to meet each such progression in its consecutive section. The cell filter enumerates all signed distances in the window congruent to i modulo i+j and requires each prescribed residue to occur. Use that filter in the upper count of occupied cells and the layer and surplus recurrences already proved.

If this upper bound exceeds the target, choose an unused step d. The same absence calculation now uses width R≤Q in place of Q. Whenever the absence cost reaches the excess, one may assume such a regular progression exists. At steps two and three, or at a step up through five with at least that many selected roots, use the excess computed with dry to avoid any duplicated credit. For the other steps all protected costs are independent of that step. The code searches the monotone absence cost for a sufficient radius, and enumerates each possible residue there. The grid in the window must have at least L points and meet every earlier grid in its own window, because the selected regular members pairwise intersect. If no residue works, the node is impossible. Otherwise every surviving residue must close. Depth and operation limits return an unresolved result only.

[proj114.py](proj114.py) optionally uses these same conditions also at selected roots, via [weight114.py](weight114.py). At each root every prescribed grid must meet the effective interior trace, since the effective interval contains the central square. Ignore a condition when the root itself could meet it. Otherwise intersect the possible positions with the effective interval excluding earlier roots. Every hit must be one of these positions. Thus the exceptional one-pair shape costs nothing when its positions at d,2d,−2d cannot meet all conditions. In the nonuniform layer calculation a proposed trace step can be omitted if even its entire grid about zero misses an obligation.

For singleton uniform supports, apply the obligations directly in the petal test in match109. Now the longer petals can give weight one when a shorter petal cannot meet the same conditions. A reflected exterior pair with positive deficit has just one interior petal point, and that point has to lie in the intersection of all required sets. With an exterior-interior support at b and y, the petal point a must meet each obligation missed by b. For b on the left, all possible partners a lie within the last u positions of the effective interval, where u is the earlier rectangle bound on their number. Indeed extending from any such a to the right endpoint gives the same uncovered rows of that rectangle for each of those columns. The reflected assertion holds when b is on the right. Count just the positions meeting the remaining obligations. The guarded and unguarded costs of this shortened menu bound the corresponding counts under the node assumptions, so they may be used to choose later steps in exactly the same way.

The size-five run at n=58 with the pair flag is recorded in [balcony111-58-43.log](balcony111-58-43.log).

    python3 -I -B balcony111.py 58 4 43 --fast84 --fast104

[proj116.py](proj116.py) repeats the selected-root projection with at most five nonpivot roots. The same conditional short-support argument works unchanged. Independent recurrence checks for the slot matching and layer bounds are in [check114.py](check114.py) and [check114.log](check114.log). The size-four pass at n=59 used [balcony110-59-41.log](balcony110-59-41.log).

    python3 -I -B check114.py
    python3 -I -B balcony110.py 59 4 41 --fast84 --fast104

## Enumerating the deficit below four private pairs

For k=h=4 and measured length at least five, [balcony117.py](balcony117.py) also uses [slots115.py](slots115.py). At a selected root c translate c to zero. Each row X assigned there uses the set M(X) of unspanned pairs away from zero. These sets are disjoint among rows at that root. The price four per row is therefore at most the available pair count plus the sum of 4−|M(X)| over the rows with one to three unspanned pairs.

[radial115.py](radial115.py) enumerates exactly the latter shapes by taking nonzero points in the order 1,−1,2,−2,…, restricted to a total diameter less than n. For x,y the necessary and sufficient test for being spanned in X through zero is that all multiples of gcd(x,y) between the least and greatest of 0,x,y occur in X. This grid is coarsest, and any admissible progression has step dividing that gcd and includes the entire grid. When adding the point of larger radial rank, any required point other than the two endpoints has already been processed. In particular an absent term cannot be inserted later. Thus the missing set can only grow, so the recursion can discard a prefix immediately upon reaching four missing pairs. Every crooked row through zero has at least one missing pair. Otherwise taking a nonzero term of minimum absolute value shows every other term is an integral multiple of it, with no gaps.

For a left root at distance i use its effective interval [−l,t] in the coordinates about the root, with l=A−i−1, t=T+i−1−u and u the terminal width. Reflect this convention for a right root. Earlier roots exclude the positive offsets 1 through used. Put z'=z−(A−i)u. The two sides of the actual board extend at most o positions to the left and u+o to the right, with total extension u+o. A shape must fit some such split. For every missing pair x<y inside the effective interval we require x<0, y>i, and

    (l+1+x)(t+1−y) ≤ z'.

Indeed such a pair must be uncovered in the opposite arms, and its outward rectangle within the effective interval is disjoint from the deleted columns. We need no further test for a pair involving a position outside the interval.

Call a shape generic when it has exactly five points and three missing pairs all incident to one vertex y. For all other shapes the preceding tests suffice for the bound used in rare. Assign each shape a mark equal to any one of its missing pairs, deterministically preferring a frequently occurring pair. At each mark take the largest deficit of a surviving shape assigned there. Summing these maxima is valid by privacy.

### Generic shapes

Deleting y leaves a four-term progression through zero. Indeed each pair of the remaining nonzero terms is spanned through zero without using y, since otherwise a pair with y would be spanned. The minimum-absolute-value argument applies. At fixed y the three nonzero progression terms of these rows form disjoint petals by the missing-pair property, so there are at most

    P=max(4,floor((n−2−used)/3))

rows with this y. Call it rich at that root if there are at least five. An avoider of the root of size at most four has to contain every such y, so there are at most four rich labels at any one root.

For roots where the next test fails we use only the independent three-slot bound and do not assign rich-label restrictions. At the remaining roots put

    D_L=floor((l+o)/3),  D_R=floor((t+u+o)/3).

Require twice min(l+1,t+1) to exceed max(l+o,t+u+o) and require max(D_R−i,D_L+i)<Q. Here Q is the covered square width even if no uncovered corner is forced. All labels outside the effective interval lie outside the covered square. Suppose y lies inside the effective interval. The progression cannot extend on both sides of zero. Its nearest points on each side would both lie in the effective interval by the first test, so the one on the same side as y would be spanned with y through the root by an ordinary trace. For the same reason a one-sided progression must extend on the side opposite y. Its nearest nonzero point lies in the covered square by the second test, using also i<Q. Hence y lies outside this square, because its pair with the nearest point is unspanned. This proves that no label at a tested root can itself be a selected root.

Rich labels at two distinct tested roots must be equal. Otherwise choose an earlier rich row missing the later root and later label, which is possible by disjointness of its class's petals and the label restrictions. Its own root is absent from every row of the later class. It has just four other points with which to hit five disjoint petals of the later class. Consequently one may consider two cases. In one case each tested root has at most one rich label. In the other, one exceptional tested root has at most four and all the others have none.

Let a,b count distinct used labels in the effective interval, respectively on the negative and positive sides. They obey a≤A−Q and b≤T−u−Q by the preceding square restriction. A negative label has a positive progression of step at most D_R. If D_R≤used no such label is possible. Otherwise it has uncovered degree within the effective interval at least t+1−D_R, since the pair with the nearest point is unspanned. Every additional row at that label raises this lower bound by one, by distinctness of the steps. A positive label has the reflected bound l+1−D_L. The sums of their degrees count at most z'+ab edges with repetition. Hence their total number of rows is at most

    z'+ab−a(t−D_R)−b(l−D_L).

Each individual degree lower bound is also used to limit a and b. When the allowed number of rich labels at the root is K, first allocate up to K premiums of P−4 each to the o+u positions outside the effective interval, starting from four per position. Allocate any remaining premiums to the a+b interior labels and cap the interior count by the degree bound. This maximizes the upper estimate because each premium can increase the interior contribution by at most P−4. Maximize over a,b.

### Combination and checks

Use twelve units per measured row and choose independently at each tested root between three copies of this four-unit argument and four copies of slots111. The three-unit argument alone suffices at the untested roots. A removed pair slot saves at least three of these twelve units. Thus the earlier root omissions, and the larger of the slots111 and guard99 protected deductions, are available with multiplier three. Each step costs at most four times its deficit before this multiplication. Retain the full degree correction in twelve-unit scale. The terminal-width recurrence from slots103 now has three values at each state, allowing no rich labels, one at each root, or one exceptional root with up to four. In the last case use the maximum of assigning the exception to the new root or to a previous one. Combine the two sides and pivot respecting that same choice. Convert back to the doubled scale by division by six, rounding down.

[check115.py](check115.py) independently generates each possible rooted subset of span less than n by plain masks and tests every integer progression step through the root. The resulting list of shapes, missing pairs, and generic labels equals that of radial115 through n=14. See [check115.log](check115.log). The larger boards use the proven monotone recursion directly.

    python3 -I -B check115.py

## Using required central hits to count nearest pairs

[balcony118.py](balcony118.py) tests Q²>e individually for the possible covered squares after excluding impossible corners. The largest square has width at least a−floor(sqrt(z)), but this coarse width can be unattainable when the arms are very different. For Q<a the corner has at least (a−Q)(n+1−o−a−Q) cells, by the allowed range of either arm. Exclude a width when this exceeds z. All subsequent arguments use Q²>e only for the widths retained.

[balcony119.py](balcony119.py) applies the active-grid projection even when H=0. Then no unassigned groups are possible, but the central regular progressions still restrict selected-root rows. [proj119.py](proj119.py) uses [weight119.py](weight119.py) and [nearest119.py](nearest119.py).

At a selected root c, let I=[lo,hi) be the effective interval of weight114. Let z' be its residual uncovered-pair allowance after deleting the terminal columns and earlier root degrees. Suppose at least one required central grid cannot be met at c. Use a covered square of width w containing c and every required grid. For a forced corner take its given Q. Otherwise the maximum of the grid widths and 1+|p−c| suffices. The quantities

    a=p−lo+1−w,    b=hi−p−w

are the numbers of positions outside the square in I on the two sides. The a by b corner, when forced, is disjoint from the earlier degrees already deleted. In that case reserve z'−ab positions for the remaining uncovered pairs. Without a forced corner reserve z'. In both cases omit all a by b positions in the following density argument, including when that corner was not known to be uncovered.

If the trace of a row on I is crooked it has two distinct nearest distances h,j on the two sides of c. Indeed every one-sided trace is an arithmetic progression through c. Equal distances give one progression. The nearest pair is unspanned, hence uncovered, and these pairs are distinct among assigned rows. It straddles p as well as c and avoids all earlier roots. At least one endpoint lies outside the square. If both did, no point other than c of the trace would be inside the square, impossible. Therefore exactly one endpoint is inside, and the ray from c to that endpoint must meet every grid that does not admit c. For a proposed nearest distance v it is necessary that each such grid offer a nonzero offset on this side, not an excluded root and divisible by v.

For the left side let B=c−lo and count the acceptable steps v in descending order from B−a down to one. Exclude steps reaching an earlier root or failing to cross p. For a current v with k acceptable steps encountered so far, the ratio k/(B+1−v−a) bounds the fraction up to its position when scanning from the outer end of the square inward. The maximum over accepted v suffices also for prefixes ending on a rejected step. At any fixed far right endpoint, the eligible uncovered positions in this strip form a prefix. Any earlier root exclusions are at the inner end. Thus the count of possible nearest pairs is bounded by that same fraction times the uncovered count in the strip. Apply the reflected argument on the right. The two strips are disjoint, with total uncovered count at most the reservation above. The larger ratio times that reservation, rounded down, is an upper bound C. In the unforced case the prefixes must still count only strip cells, since counting the shared outer rectangle in each strip could charge a cell twice.

Instead of two units per interior pair slot one may now pay four units for each of these at most C rows with crooked trace. Retain the other charges unchanged, even those formerly covering the shortfall of a crooked trace. Progression traces use no interior pair slots. This gives the nonnegative gain max(0,2z'−4C). For the unguarded estimate this is available at every tested root. For the guarded estimate use this gain only at roots not on the residue masks used to charge a regular allowance. When the active residue is known, omit the other residues in that minimization because all regular intervals of a fixed step belong to just one residue. If some residue has no root and the guard routine drops that entire step, the result remains an upper bound. The single-root protected alternative can also still be used without the new gain.

[check119.py](check119.py) independently compares this estimate against a direct scan of possible nearest pairs on synthetic Ferrers diagrams. The [recorded tests](check119.log) include both forced and unforced corners. The argument above is independent of the test sample.

    python3 -I -B check119.py

## Recent branch and projection variants

* [balcony117-57-43.log](balcony117-57-43.log) reports a pass for the 57-point branch with the pair flag.
* [balcony120.py](balcony120.py) includes the separate reserve in [four120.md](four120.md). [balcony121.py](balcony121.py) and [balcony122.py](balcony122.py) expand the set of cases where the projection is tried, without changing its proof. [sweep123.py](sweep123.py) records all unresolved singletons up to a search limit. Each unresolved singleton has its four geometry coordinates fixed and its D determined. The search interval splits and decreases are the same as in [verify_lower.py](../../independent/next279/fjord/algebra/verify_lower.py). Hitting a limit is a failure. A complete list of unresolved singletons is reported as a failure with the 'leaves' tag. A later check need only eliminate those same singletons when this tag is present. An incomplete list does not suffice.

    python3 -I -B balcony117.py 57 4 43 --fast84 --fast104

### The corner when no central hit is required

[nearest124.py](nearest124.py) keeps the required-hit test when available. In its absence use the forced corner if there is one. Of the a left positions in the effective corner take the f farthest for which twice the distance from c would exceed the actual board length from c in that direction. Similarly take g on the right. The f by g rectangle lies in the corner. If an unspanned nearest pair lies there, neither nearest step can be repeated even once on the same side. So the crooked trace on the effective interval is a triple. The measured row has at least one outside point, say y. If y lies to the left, its pair with the left nearest point is unspanned. Indeed any progression in the row containing c and that left point has step equal to the left distance since no intervening point occurs. Its second left term would lie off the board. The same argument holds on the right. Write x,y' for the two true exterior widths of the effective interval. Privacy of those last pairs bounds the number of nearest pairs used in the f by g rectangle by xf+y'g. Hence the cap on all crooked traces is

    z'−max(0,fg−xf−y'g).

Whichever cap is used, all four units are already paid for each such trace. Thus besides the two units per interior pair slot, also remove the extra units formerly charged for a possible one-pair shape. Those units were needed only for crooked traces.

One can make the grid protection compatible with the nearest gains at more roots. On each active residue choose any subset of up to two eligible roots. Either use the guard107 correction as before, blocking nearest gains precisely at those selected roots, or use only the exterior estimate from guard89. For the latter set the marked tails equal to the true exterior of J with no corner. Every pair then marked has a point exterior to every effective interval, so these marks can be used even at a root receiving the nearest gain. When the steps both mark the same root revert there to the previous double estimate before subtracting the duplicate bound. The same upper duplicate bound works when a list was restricted to the true exterior.

[weight124.py](weight124.py) and [proj124.py](proj124.py) also allow this estimate with no active residue yet. In [nearest126.py](nearest126.py), [weight126.py](weight126.py) and [proj126.py](proj126.py), an absence test for step two or three can still keep the protected contribution of the other step. Drop the single-step alternatives that would use the missing step and set its entire marking list to zero. This bound can replace the unguarded cost in the same absence calculation.

### Short rows on branch one

Let a,b be the two worst points and k=h=4. Every row shorter than four contains both. Use t for the number of triples and L₀ for the number of crooked triples. Let G be the ordinary target for the measured crooked rows, with the standard reserve n−2 for short crooked rows and one for a possible pair. Let γ be gain, the increase to the target when there are no short members. If there is no pair, we can pay all triples at cost t in the increased target, for a net increase γ−t. This convention counts ordinary triples again if present, which is harmless.

If the pair a,b is present, no row misses both. A four-avoider of a contains b. Count through a first with b first among its four partners. For any of the L₀ crooked triples, a row of measured size containing both a,b cannot contain the third point, since their intersection would be that crooked triple. Thus the first pair has L₀ additional exclusions. Count through b avoiding a with three partners, since its four-avoider contains a. The cost is at most

    C(n,4)+C(n−1,3)−L₀ = 7n−26−L₀,

where C(N,b)=b(N−2)−binom(b,2). Subtract the short reserve remaining, n−2−L₀, giving 6n−24.

Suppose there is no pair and t≥5. No four-avoider of a can miss b, since it would have to contain t distinct points. The symmetric fact holds at b. Keep the preceding estimate on the rows hitting a or b. For rows missing both, they contain the t third points, hence there are at most max(1,n−2−t) by the fixed-pair theorem with their common intersection, as in four120. Also return the unused pair reserve. The net bound becomes

    6n−25+max(1,n−2−t).

Therefore if G≥6n−24 the only remaining possibility has no pair and t≤max(4,7n−28−G). This proves the gain used in [short125.py](short125.py) and [balcony125.py](balcony125.py).

For clarity, the previous rawcost criterion also applies in cases with a pair or at least two triples. Count every crooked set through a including shorter ones at cost C(n,h). For h>4 the four-avoider at b always contains a. For h=4 with at least five triples or a pair, use the same argument. This costs C(n−1,3) through b avoiding a and at most n−4 outside both. The short reserve has already been covered. For h=4 and two to four triples without a pair an avoider at b might miss a. The extra cost C(n−1,4)−C(n−1,3)=n−6 is at most the unused reserve n−2−L₀ even when counting only measured rows through a. These alternatives justify using the larger of the old and new available gains.

### Choice of ordinary pivot

For [balcony128.py](balcony128.py) take a common pivot p of the ordinary intervals nearest the midpoint of J. The preceding inequalities were valid at any common pivot. If |A−T|≥2, reflect so that A>T. Then p is the latest start of some ordinary interval, since otherwise p−1 is a closer common point. Therefore every regular grid interval has right endpoint at least p, which itself is at least A−1 on the zero-based board. On a fixed residue grid the common intersection contains the earliest right endpoint. Thus the count of measured regular intervals on that residue is bounded by the maximum number of eligible intervals through a grid point at least A−1.

[tilt128.py](tilt128.py) evaluates this by enumerating the residues, using the existing pivot penalty, and subtracting the restricted maximum from the full regular cap. If A is replaced by a lower bound, the result remains a lower bound for the unused allowance. In particular for a box with fixed o and lower imbalance α≥2, the longer arm has at least floor((n+1−o+α)/2) positions. In the flank calculation take the componentwise maximum of this loss and the original lower loss at the same measured step. In the direct root estimates use all losses against the unguarded calculation, or only the steps from six upwards against the protected calculation. This avoids reuse of any allowance.

### Exterior width and actual side split

[weight129.py](weight129.py) and [proj129.py](proj129.py) use the same guarded calculation with up to nine exterior positions. The same support enumeration applies, including in compiled mode. [weight129a.py](weight129a.py) also clips the root terminal widths at the actual covered square for an unforced corner. [cache129.py](cache129.py) memoizes only the rectangle formula pairs.

The additional argument to drop the test 2o<d in the weighted estimate concerns a crooked triple trace P on the effective interval. All other arguments in the weighted proof use only the lower distance d to exterior positions, the bound 2d>M₀ where M₀ is the maximum distance to a board endpoint, and separation of the selected roots. Write P={−b,0,a}, a,b positive and unequal. We must supply two units besides the interior pair −b,a. With one exterior position the old proof applies verbatim. To span it with a on the positive side requires exactly 2a since there is no other positive point, while on the negative side it would have to be −a. With two or more exterior positions a deficit is possible only if at most one cross pair is unspanned.

Some exterior position must then span with both a and −b. Reflect so such a position is positive. Spanning with −b forces the position to be b. Indeed b cannot be an interior positive position of the row, since the only such position is a. Hence b is at least d and 2b is off the board. Spanning with a forces b to be a multiple of a at least 2a. No other positive exterior position can span both. No negative exterior position can span either one, as 2b is too large and a<d. Thus if three or more exterior positions occur the full cross charge is available. With two, there must be another positive one spanning with a. The positive sequence must consist of a,2a,3a. The only new shapes are therefore

    {−2a,0,a,2a,3a} and {−3a,0,a,2a,3a}

or their reflections, with 2a and 3a exterior. Charge one extra unit per feasible shape, testing grid hits and the required uncovered rectangle for the two nonzero interior positions. These units are removable when using the independent bound on all crooked traces.

[weight130.py](weight130.py) evaluates the same weighted argument separately at each true split of the exterior of J. The smallest distance to an exterior point can omit a side with no exterior positions. The maximum possible distance to a board endpoint uses the actual two board endpoints. All conditions in the proof concern only positions present on this board. In particular, when an exterior point is spanned with a term by a progression with a step less than its distance, its first positive term is still interior, since the step is at most half that distance. The support calculation retains the common true split for all roots.

Under the nearest-to-J-midpoint convention, for A>T+1 the latest start p is now known exactly when the exterior split is fixed. Take the earlier restricted-pivot calculation with this value of p whenever it lies past the board midpoint. Reflect when T>A+1. The routine can deduct this regular loss on all steps from four upwards, since its protected charges use only two and three. For steps two and three maximize over the subsets used for protection, charging the corresponding pivot loss on all remaining steps. This estimate is used on its own, outside the active projection.

### Refined four-term petal capacity

[slots131.py](slots131.py) uses the following changes to the generic shapes of slots115. [packing131.py](packing131.py) lists all possible petals of a four-term progression through zero. For each signed nonzero d they are

    {d,2d,3d},  {−d,d,2d}.

Keep only petals on the board avoiding every earlier selected root. The maximum number of disjoint petals bounds the number of rows at each fixed label. Take the maximum over possible splits of the exterior positions. The recurrence for this maximum picks a petal and considers omitting it or taking it and deleting all petals intersecting it. It may first split the list by removing factors two and three from |d|, since intersecting petals give the same remaining integer. For one-sided positive or negative petals alone use only the first displayed type with the indicated sign, enlarging the corresponding arm to its maximum possible length. These last two bounds can be applied to the total over all used labels with the specified orientation.

The nearest point of a one-sided petal must lie in the effective interval, and its distance from p must be less than the square width. The code tests these sufficient conditions explicitly, using the largest possible steps in the two directions. For a two-sided petal with an interior label, the petal point in the direction of the label must be outside the effective interval. Otherwise the pair would be spanned. Count all these possibilities separately by unmatched. If the effective arm in that direction has length k away from the root, the absolute step must exceed k. Both signs of the step and a second multiple on one side must fit on the board. For each orientation, the number of possible interior labels is at most the available arm length after removing earlier roots. If the opposite point at distance d is interior too, its pair with the label must be uncovered, giving the additional bound floor(z'/(k'+1−d)), where k' is that other arm's length. Summing over the signs and steps gives an upper count of these rows without any further restrictions. Every remaining generic label is outside the covered square.

For the remaining generic rows distinguish whether there is a class at a tested root with the same label on six or more rows. If none, each label costs at most five instead of four and the extra unit is needed on at most four labels per root, by the four-avoider. Otherwise fix such a class at a root c with label y. Every five-point row must hit c or y, since its other petals are disjoint. At each other tested root any label other than y has at most two generic rows, since each uses c or y in a disjoint petal. The roots themselves are distinct, and no counted label is a selected root. Allow one label its full petal capacity at every other root. At c use the original premium on at most four labels. This gives three states for the terminal-width computation, respectively the cost away from a distinguished class, the cost when no such class exists, and the cost at the distinguished root. Keep the unique distinguished root somewhere in the two sides or the pivot, or use the second state everywhere. Untested roots use the independent three-slot bound in all states.

## Further five-point prices

### Paying for the corner and four protected marks

[slots133.py](slots133.py) and [slots134.py](slots134.py) supplement the preceding petal calculation. Use a left root c=p−i and reflect for the other side. Let u be its terminal width. The effective part of its right arm now ends at distance T−1−u from p. Write z'=z−(A−i)u and D₋, D₊ for the maximum steps of one-sided petals pointing left and right, measured from the root. In a forced corner there are still

    U'=(A−Q)(T−u−Q)

uncovered edges with both endpoints in this effective interval. For each interior negative label and a one-sided positive petal, the nearest positive term of the petal forces at least Q+i−D₊ uncovered pairs outside that corner, all in that label's row. Further uses of the same label require distinct steps, so each repeat costs another pair. For each positive label use Q−i−D₋ on the other arm. These two strips are disjoint because the labels are outside the square and the nearest petal terms are inside. Thus for a,b used labels on the negative and positive sides respectively, the number of such rows is at most

    a+b+z'−U'−a(Q+i−D₊)−b(Q−i−D₋).

The four-slot estimate uses a twelfth of a row as unit. Each available unspanned-pair slot costs three units, or four in the alternative three-slot estimate. At every root take the smaller total. Thus every protected pair or previously removed slot saves at least three units regardless of the choice. Up to four selected roots in a common residue can each use one protected crossing pair per candidate regular progression at that step. This costs at most a whole row when that progression is unavailable. Use the same union and overlap calculation as in slots111 with the number of crossing marks increased to four. The previous independent guard alternatives remain valid.

### Odd steps and terminal layers

[slots140.py](slots140.py) is applied only with a forced corner. Choose an integer R with max(r,s,4)<R≤Q. Split on whether any measured regular member of step two lies wholly inside the window |x−p|<R. If there is one, its parity is fixed. At a root of the other parity, every assigned member must hit this window in that parity. Previously assigned roots cannot be used for such a hit. For each of the finitely many nongeneric shapes retain only the ones meeting this requirement. For generic rows the label is outside the square, so require a petal hit in [pack140.py](pack140.py). This applies to the generic rows after the separate count for two-sided petals with an interior label. For a one-sided petal the step must be odd, and the nearest term is itself inside the window. Hence clip D₋ and D₊ to odd steps strictly below R−i and R+i respectively. An arm with no such step gives no such petal.

The following additional discount is implemented in [odd139.py](odd139.py). For the three- or four-slot calculation choose at most three or four unspanned pairs of a row, respectively, giving preference to smaller sums of distances from its root. Every shortfall on a row having fewer unspanned pairs has already been included separately. In particular this choice has no effect on any exception or supplement.

Use coordinates centered at a root of parity opposite to the specified regular member. The part of the row inside the effective interval consists of two rays of multiples of steps d,e from zero, each filled to its last point. Indeed each separate arm and the root lie in some actual ordinary interval, and the row meets it in a progression. Whenever an interior unspanned pair occurs, both rays are nonempty and d≠e. The pair of nearest points is then itself unspanned. They cannot both belong to the covered square, for an actual ordinary interval would cover them and the root. The prescribed hit shows that one of the nearest points lies inside the window. Exactly one side therefore has a nearest point in the square. Take that side first and denote its step by d, which is odd. On the other side all points lie outside the square.

Fix a point at distance y on this other side. Suppose an unspanned pair using distances kd and y is selected. Between the two rays a pair is spanned exactly when both distances are multiples of lcm(d,e). Necessity follows since the step of a witnessing progression must be a multiple of both ray steps and divide both distances. Sufficiency follows from the filled rays. In particular the pair d,y must also be unspanned. For fixed d,y there is at most one such row by privacy of this pair. If d does not divide y, all k pairs at distances d,2d,…,kd against y are unspanned and k≤4 by the ordering. If d divides y put h=e/gcd(d,e). Then h≥2, h divides y/d, and h does not divide k. There are k−floor(k/h) unspanned pairs in this list, so k≤7 and when k>4 one must have h≤5. This proves every filter used in ratio. For a fixed d only four of the pairs can be selected.

On the first side let q be the absolute distance at which the covered square ends, either Q−i or Q+i. Let t be the number of uncovered pairs against y inside that square arm, ignoring earlier roots and the root itself. The possible distances form a terminal interval ending at q−1. On the positive arm earlier roots occupy precisely the initial excluded positive positions. The negative arm has no exclusions. Pairs occurring on the same side of p are covered anyway. Thus d≥q−t, and d<q−(Q−R) by the hit requirement. The routine enumerates the union of reachable distances kd, also bounding its size by the sum of the separate four-slot limits. It finds an upper ratio ρ≥1 of that count to t. It suffices to evaluate the ratio whenever the decreasing step cutoff admits a new odd d. When t=0 there can be no charged pair.

The noncorner slots used as denominators are disjoint across all y and both directions. If E earlier strip degrees have been excluded, their available total is at most z'−U'−E. Therefore all charged interior pairs, including those in the corner, number at most

    z'−E − max(0,U'−floor((ρ−1)(z'−U'))).

This uses ρ≥1 and the original unweighted bound as well. Another independent bound is four times the nearest-pair row count C in nearest119. Since z'−E≥U', this gives the additional option to save U'−4C slots. Only the larger of these two guaranteed savings is used. Neither estimate depends on the terminal-width maximization at other roots.

[guard139.py](guard139.py) keeps these gains separate from the protected marks. For the active case, restrict the step-two residue and mark only roots of that parity, even for step three. If there is no central step-two regular member, one option is to deduct the absence price and use only step-three marks. Alternatively, in the pivot enumeration at step two add the number of central progressions through the proposed pivot to its regular penalty. Each such progression has both endpoints strictly inside the square. Every crossing mark uses an endpoint at the extended tails of the arms or a pair in the forced corner. The tails are outside the square since the terminal widths are clipped. The marked progressions and the extra absent ones are disjoint, so this pivot count is valid with up to four marks per step as before. Trying several R is a search for one radius at which all three alternatives fit the target. Early exits reporting an unresolved bound discard no mathematical case.

## Split degree budgets for the nearest groups

[group142.py](group142.py) applies with no exterior positions and size at least five. [group143.py](group143.py) allows exterior positions and size L equal to four or five. Both require h=k=4, and use a forced corner. As in the layer calculation the first and second shifted coordinate ranges have lengths a=Q−1−r and c=Q−1−s. Write D=z−U. Let E be the total uncovered degree of strip positions. The remaining group budget has d=D−E available. In taking its minimum possible value one may use

    E ≤ r min(T−Q,floor(D/(Q−r))) + s min(A−Q,floor(D/(Q−s))).

If z is an upper bound, unused budget can be added freely. Split d into u for the right positions Rᵢ and d−u for the left positions Sⱼ. Monotonicity gives

    Rᵢ ≤ min(T−Q,floor(u/(Q−i))).

Write wᵢ for this bound. Discrete opposite ordering with the downset of eligible groups gives the total right private-position bound W=floor(Hu/a), and the left bound Z=floor(H(d−u)/c).

First bound right interior singletons, meaning rows with just one private position and that one in the right arm of J. At (i,j) put g=i+j. If the section ends on the right at p+j, it must have at least L−3 extensions to the left. Hence i+(L−3)g<A+o. Call such a singleton ordinary. As before, two different groups with an ordinary singleton of the same gap must have the identical private position. If more than one group occurs, choose a member omitting that private position of size at most four. It must meet each of the pairwise disjoint sections, so there are at most four groups. Thus at a given gap the allowance is the maximum of the largest wᵢ and the number of possible groups with wᵢ positive clipped at four.

If p+j+g lies in J, the right private position must be the midpoint, at distance j+g/2 from p. This must lie in the last wᵢ positions. When L=5 we need another section point. The second right extension cannot lie in J since an intervening midpoint would then also occur and be private. Allow either a left extension or a second right extension in the exterior. If the first right extension itself lies in the exterior, allow wᵢ choices unconditionally. Sum these prices over all possible group cells using (i−r)(j−s)≤H. Denote the result M and the reflected result X.

There is another bound on rows using only right interior private positions. Those using two or more such positions have right trace in J beginning with a step t≠g. The first point after p+j is private and a second term at distance 2t must fit in J. Thus

    T−j−wᵢ ≤ t ≤ floor((T−1−j)/2).

No two members in this group use the same t since the first extra position is private. The number of additional choices is at most max(0,wᵢ−floor((T−j)/2)). Add these contributions to M to get N, and similarly get Y by reflection.

Let B be the earlier doubled exterior estimate half expressed in ordinary row units. Use any of three group prices,

    B+floor((W+Z+M+X)/2),    oH+N+Z,    oH+Y+W.

The first follows by counting private positions and singleton bonuses in doubled units. For the other two count all rows with any exterior private position first, then rows with a left private position, or with a right private position respectively. The remaining rows meet the one-sided test above. Maximize the minimum of the three prices over u at each d. The deduction in cut is the positive part of the least saving in b-scaled units against Hd+bB, over the allowed d. Here b=min(a,c). This is a direct row bound with the given B. It is not reused in any test lowering B.

## Longer lists of selected roots

[weight144.py](weight144.py), [weight144a.py](weight144a.py) and [proj144.py](proj144.py) admit up to nine selected roots. The support calculation still operates on at most seven at once. Split a longer list of eligible roots into two consecutive parts, both of length at most seven. Keep the original full list of forbidden earlier positions in constructing each menu. Omitting the support constraints between parts gives an upper bound on the total. Either split after the first seven or before the last seven, and take the smaller upper bound.

## Exact residuals

The search in [sweep123.py](sweep123.py), [sweep128.py](sweep128.py) and [sweep144.py](sweep144.py) follows the ordinary box verifier, recording up to 80 unresolved singleton leaves before stopping. Only an exhausted queue gives the terminal message with a count tagged 'leaves'. A line reporting a geometry in place of this tag gives no result for the entire board. When the queue was exhausted, [cover144.py](cover144.py) verifies the tag, branch, and exact number of singleton lines, reconstructs their unique geometries, and checks every one by the stronger gate. Passing this second step proves coverage of the union.

After the three accelerator builds already described, replay n=61 and the first branch by

    python3 -I -B sweep123.py 61 4 41 --fast84 --fast104 >sweep123-61-41.log
    python3 -I -B cover144.py sweep123-61-41.log --fast84 --fast104

The first [log](sweep123-61-41.log) exhausts 6,655 boxes and reports 15 singleton leaves. The [second log](cover144-61-41.log) verifies all 15.

## Simultaneous strip and regular-grid estimates

The drivers from [balcony145.py](balcony145.py) onward use the actual exterior split in the active-grid calculation too. For the size-four pricing, the restriction d>2M ensuring support separation can use d>2(M−1), since the full list consists of M consecutive positions. No half-distance from a potential exterior point can reach a different selected root. If a side has no exterior, omit it from that distance test.

### Exclusions forced by the strips

Suppose the strip cutoffs are r and s and the covered square has width Q. When r>0 there is a member whose nearest left point is p−r and whose right points, if any, have distance at least Q from p. It misses the entire interval

    [p−r+1, p+Q−1].

When s>0 there is analogously a member missing

    [p−Q+1, p+s−1].

Consequently no regular grid member at any step can lie in either of the applicable intervals. This gives a lower bound on unused allowance simultaneous with the protected-slot counts.

Fix a step d, a residue, and a pivot on its grid. Enumerate all length-at-least-L progressions on the grid through this pivot. The number lying in either forbidden window follows by adding the two restricted counts and subtracting their intersection. Each restricted count is zero if the pivot lies outside the window. Otherwise the count is the usual interval maximum minus the pivot penalty on the shorter grid in that window. Add this exclusion to the full-grid penalty. Also impose the compulsory direction of the pivot when p lies to one side of the midpoint of J, as for tilt128. Inadmissible pivots are assigned the whole grid maximum as penalty. This is sufficient since the true count is bounded using an admissible pivot. In the absence of all measured intervals of that step, one can still choose an admissible pivot, in particular for d=2,3 when the square contains representatives of these residues. The formula is in [strip146.py](strip146.py).

In [strip147.py](strip147.py) also fix, for step two or three independently, a possible central window of radius R≤Q. If some measured interval of that step lies in the window, fix its residue and require the common pivot to lie in the window too. This is encoded by a negative signed R. If none lies there, add the counts inside this window to the forbidden union by inclusion and exclusion with the previous two windows. Signed R equal to zero leaves that step unconstrained. The active case also gives the usual obligation on the interior traces at the selected roots.

### The combined deduction

In [guard146.py](guard146.py) and [guard147.py](guard147.py) the step-two and step-three estimates are in four units per row. The previously counted exclusions are wholly within the square. Every protected crossing interval, including one used for a second mark on the same side, has an endpoint in an exterior tail or extended tail or has both endpoints in the forced corner. Thus none was excluded. For a fixed residue the minimum modified pivot penalty plus the grid-length loss is an unconditional lower bound F on the unused allowance Δ_d. Deduct 4F separately. At each pivot use its nonnegative excess over the minimum as the new penalty in the protected-pair estimates. These estimates now have the same form as before, with residual allowance Δ_d−F. At most two roots of the residue are marked, and each absent candidate interval costs at most two units at each. This remains within four units of residual allowance per absence.

In the two-unit crossing estimate, a crossing of the extended tails costs just one guaranteed unit unless the relevant endpoints are both interior for this root. One can always use the original guard100 rule, giving the extended tails one unit and permitting additional same-side marks only for the true exterior. For disjoint root choices one can use the guard107 alternative. Minimize over the root's two effective exterior widths on this residue. These range from the true exterior widths up to the extended tails. Pay one unit for a crossing with an effective exterior term and two for a known interior crossing. Use the extra same-side assignment with these effective exterior widths. When a root is used at both steps, return there to the original estimate and the previous overlap deduction. The alternative bare mark uses only the true exterior and is compatible with the interior nearest gain. Thus the same subset enumeration as nearest126 applies. For steps from four onward deduct four times the direct strip loss. [weight149.py](weight149.py) tries the single step-two test first and then optionally splits any unresolved alternative at step three. The radii are choices of proof, and all absence and residue cases must succeed for each choice used.

When Q=min(A,T), the corner has area zero and all its cells are vacuously uncovered. The hypotheses using a forced corner can then be used even when Q was the guaranteed full width. This applies to [balcony148.py](balcony148.py) and later.

### A single avoider at a root

[anchor150.py](anchor150.py) further restricts the size-four support menu. The effective exterior is fixed at the root c. Pick one member B avoiding c of size at most four. Let D be the exterior positions of B and let k be their number. For each short support not hit by B, its disjoint petals are internal to the effective interval and must all hit B. There are at most 4−k such petals. This bounds the effective multiplicity too, since the latter was introduced only as another upper bound on the deficit price.

Consider supports consisting of one or two exterior points and those consisting of a single exterior point y with one interior point b. The latter have either b=−y or b=y/2 in centered coordinates. A given b identifies at most one such support. Indeed if both forms occurred for this b, the first would give |b| at least the exterior distance d, and the second would require a board point at distance 2|b|, contradicting the distance test. Thus after fixing D at most 4−k additional supports can be hit by B. Use one less if there is an actual ordinary interval in the effective interior disjoint from every support. A sufficient test is that the square of width R=1+floor(√e) lies in the covered square and every support misses all positions of distance below R from p. The R² possible endpoint cells include an actual member, because at most e covered cells are absent.

The implementation starts with full prices for all supports meeting D and clips all others to multiplicity 4−k. Additional supports can only have the mixed form and each affects just one exterior price sum. At each exterior position restore the missed increments in decreasing order, truncating at the usual v bound. Take the largest allowed number of increments over all positions. Maximize over the feasible D. This bounds the support price at each root separately, so it may also clip the per-root total in each simultaneous representative choice. [weight150.py](weight150.py) and [weight151.py](weight151.py) use this rule without and with the optional central-grid tests respectively.

## Unreachable corner pairs

[far157.md](far157.md) gives the two-ray exclusion, the matching fallback, and the changes needed without short avoiding members. The improvements were incorporated successively in the balcony drivers through [balcony158.py](balcony158.py). The independent supplemental test [check151.py](check151.py) checks the arithmetic for the strip exclusions, odd-step unions and selection of exterior supports. Its [log](check151.log) records the tested counts.

## Simultaneous degree split with fixed terminal widths

[weight159.py](weight159.py) and [weight161.py](weight161.py) use the four-unit estimate with the savings in [far157.md](far157.md) and the split-degree costs together at each choice of the two nondecreasing width vectors. Keep the strip total E and the last widths X,Y. Put a=Q−1−r and c=Q−1−s. When the corner is forced the remaining degree expenditure is at most

    d=min(z−U−E, a(T−Q)+c(A−Q)).

One may pad the two degree vectors separately until this total is reached. Each is nondecreasing and can be increased towards its constant upper bound, so all the old upper bounds by degree remain valid. The amount u on the first side must now satisfy

    max(aX,d−c(A−Q)) ≤ u ≤ min(d−cY,a(T−Q)).

For each such u, use the three prices of group143 and also W+Z+ox, where x is an upper bound on the number of actually possible nearest groups. In both of the old prices that use oH one may use ox too. Each group uses at most o exterior private positions. For x the projected-grid recurrence is applicable whenever there are obligations, otherwise use H. The first old price retains the original exterior bound B, with no reduction from x. Maximize the minimum of the four costs over u. This is [group159.exact](group159.py). It can be combined by minimum with the original layer price for the same E. In the implementation the regular and root component is in four units per row before multiplication by b/2 and rounding down. The remaining bound is in units 2b per row.

The search in [sweep161.py](sweep161.py) has a 5000-leaf interrupt and uses the preceding proof only on selected boxes. Limits on a degree-vector product decide which tests to try. In the split by steps two and three the program may return inconclusive early when the case of neither central grid is expensive. These shortcuts can only cause additional subdivision or recorded leaves. The completion protocol remains the one described under Exact residuals, now with [cover161.py](cover161.py).

The n=56 branch-one queue also exhausted, with 9,142 boxes and 76 leaves. The stronger estimate cleared every recorded leaf. The two logs are [sweep128-56-41.log](sweep128-56-41.log) and [cover161-56-41.log](cover161-56-41.log). Replay with

    python3 -I -B sweep128.py 56 4 41 --fast84 --fast104 >sweep128-56-41.log
    python3 -I -B cover161.py sweep128-56-41.log --fast84 --fast104

## Smaller terminal regimes

The later drivers add the estimates in [corner170.md](corner170.md), including the mandatory short avoider and active-grid estimates when o=0. The geometric upper bound in test after version 172 can assume A≤T by reflecting the entire board. When A=T one can reflect to put r≤s. Neither the budget nor the calling geometry distinguishes the two orientations, and the root-order argument only needs one chosen orientation. For the test count in quick172 and its successors one can use the more precise upper bound on the number of nondecreasing width lists with last widths X,Y obtained by fixing those widths and using combinations with repetition on all earlier entries. Omit the final-width choices violating either projected area bound even at E=X+Y. Limits on this count only govern which of the valid majorizations are attempted.
