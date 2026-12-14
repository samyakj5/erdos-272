# Double charging by short intervals in the ordered member

This proof works on any finite interval of integers. In the program the board size is at most 69. Let a family have nonempty progression intersections between distinct members. Assume every point x admits a member of size at most h omitting x. The application below uses h=4. Charge only crooked members of length at least four. An ordinary interval means a member of step one and length at least three.

## The two charges

In the increasing list of a crooked member, call an interior term a break when the incoming and outgoing gaps differ. There is at least one. If there are two or more, take two of the breaks and for each charge the outer pair of the consecutive triple centered there. If there is only one break, charge its outer pair and also that of a consecutive block of four terms extending this triple by one term. There is always at least one such extension. The charges of each member are distinct. Every charged interval cuts an exact crooked triple or quadruple from that member. No ordinary interval contains the charged pair, since its intersection with the member would then restrict on the charged interval to a crooked set.

Fix charged endpoints x<y with d=y−x. Two members using these endpoints have an intersection that is a progression containing both. Its restriction to the closed interval [x,y] has either two or three terms. Four would force the whole crooked four-term trace of one member. In the three-term case both traces contain the midpoint. A charged triple cannot do this. A charged quadruple has gaps a,a,b or b,a,a with a≠b. A midpoint forces b=2a. Thus the only exceptional traces relative to x are

    {0,a,2a,4a}    and    {0,2a,3a,4a}.

There is at most one member per trace. The possibility of both requires 4|d and also permits charges on the two shortened intervals [x+a,y] and [x,y−a]. Denote the indicator that these necessary tests pass by δ. It is safe to ignore other restrictions on these two traces.

Consequently, on deleting at most δ members using the charged pair, the rest have pairwise disjoint remainders off the lattice

    P(x,y) = {t in the board such that d divides t−x}.

Indeed the two shared endpoints are consecutive in the common progression, whose step must then be d. This is a disjointness statement about the entire board, even for positions beyond the charged endpoints.

Write m for the number using this pair. If any short member of size at most h misses P(x,y), it must meet each of the disjoint remainders. Therefore

    m ≤ h+δ

unless **every** short member meets the lattice. More generally if one is only counting crooked members through one or both of two specified positions c,u and neither is on the lattice, then m≤2+δ.

## Local upper bounds

Suppose the ordinary union J is nonempty. Use any point p common to all the ordinary intervals and write A,T for the left and right arm lengths including p. Ordinary cells (i,j) stand for [p−i,p+j]. A cell is covered if some ordinary member contains that interval. Write z for the number uncovered, and e for the number covered but absent. Upper bounds on z and e are permitted. For an internal pair x,y a necessary condition is

    x < p < y,     (x−min J+1)(max J−y+1) ≤ z.

All cells through x,y are uncovered. A pair with a true exterior endpoint is allowed without this test. A distance of at least three is also required.

Let b,c be the numbers of three-term and four-term charges using the pair. There are d−1 possible internal positions for a triple, excluding the midpoint if integral, with no repeats. Among the four-term charges the repeated midpoint contributes at most one duplicate. Hence

    b + 2c ≤ d−1+δ.

If the lattice contains no positions before x or after y on the board, each triple charge needs a distinct position beyond the interval, giving b≤n−1−d. Count the possible quadruple extensions by trying a>0 with 2a<d, 3a≠d and each orientation whose shortened pair is allowed. These bounds give a local ceiling for b+c.

For an additional test take the least Q≥1 with Q≤min(A,T) and (A−Q)(T−Q)≤z. The square of side Q from the origin is covered. Otherwise the upper set of uncovered cells would contain the rectangle from (Q−1,Q−1), contradicting minimality, or would contain (0,0) when Q=1.

Whenever x<p<y, set i=min(Q,p−x) and j=min(Q,y−p). The i by j rectangle of cells from the origin lies strictly within the charged endpoints. If ij>e it contains at least ij−e ordinary intervals. Let M be the least length for which more than e cells there have length at most M. Some actual interval there has length at most M, so m≤M+δ by disjointness. Every triple charge has its middle point in every actual interval in the rectangle. For a common interval of left and right radii v,w about p there are only (i−v)(j−w) supersets in the rectangle. Hence b is at most the greatest v+w+1 with (i−v)(j−w)≥ij−e and 0≤v<i, 0≤w<j. This gives the tables mmax and tmax.

## Simultaneous lattice weights

For each possible charged pair let U be its local upper bound. Pay the basic price min(U,h+δ), and let the remaining weight be the nonnegative difference. The extra weight can be used only if the lattice hits every short member, which will be called the covering condition in this section. The number of charged pairs within J is at most z. For the basic prices keep just the z greatest such potential prices internally and take every exterior price. It is also valid to move any part of each remaining weight into the basic price first. The code tries truncating the extra weight at rates 1 through 4 and allowing the excess in the basic price, in addition to no truncation.

For positions s,t with s≠t let H(s,t) be the total extra weight on all candidate lattices containing both positions, counting the candidate pairs separately even when their lattices coincide. Define C_j(s) to be the smaller of the total weight incident to s and the sum of the j largest entries H(s,t) at s. The weight at s satisfying the covering condition is at most C_h(s), by choosing a short member omitting s.

The following simultaneous bounds are all valid.

1. Omit the highest C_h position. Some short member misses it, and covers every lattice under consideration. Thus the next h greatest C_h values suffice. One may separately omit p in the same way. When e<Q² some ordinary interval lies inside the central window, so at least one position of the short member missing p belongs to the window. Its last price can then be capped by the greatest price in the window.
2. Order the board by decreasing C_h, breaking ties by position. Let W be a short member omitting the first board position. Let V be a short member omitting the first position of W. Then t=|W∩V| satisfies 1≤t<h. Cover the lattices meeting W∩V at price C_h per shared position. Every remaining lattice meets both W∖V and V∖W. Each position of W∖V therefore needs at most C_{h−t}, as only h−t other positions on the V side can be used. Maximize over disjoint sets of t shared and h−t other positions of W omitting the first board position and placing an unshared position before the first shared one. Extra unshared positions may be added if W has fewer than h terms. This requires h<n, true in the application. The two-coordinate selection recurrence in span258 uses exactly these restrictions.
3. Average the latter bound over the two sides of the intersection. The t shared positions avoid the first two in the ordering by the choices of W,V. Their fees are bounded by the greatest t C_h among the rest. Outside the shared set take half the sum of the greatest 2(h−t) values of C_{h−t} on the whole board. Both sides' nonshared positions are distinct. For each t take the smaller of bounds 2 and 3, then the maximum over t.

For counting members through c or u, take the lower basic prices min(U,2+δ). The increase up to min(U,h+δ) is possible only on lattices containing c or u. Each remaining weight also requires the covering condition. At each board position add the incident increases to its C_h for these remaining weights. The two greatest such sums bound all increases and extra weights. This is the rooted function. Divide each completed estimate by two, rounding down, since every charged member contributed twice.

[span254.cpp](span254.cpp) uses only the first simultaneous estimate. [span256.cpp](span256.cpp) adds the two-position estimate. [span258.cpp](span258.cpp) uses all three simultaneous estimates and the two-position estimate. The versions each enumerate all splits of the exterior. In the replay h=k=4, so the optional separate smaller-member test for k<h is inactive.

## The short members when the top two avoiding sizes equal four

There are distinct c,u such that every member of size less than four contains both. Thus there can be at most one pair, and any triples are {c,u,z} with distinct third positions. Denote their number by t.

If the pair occurs, every member meets it. If the pair does not occur and t≥2, every member avoiding both c,u contains the t third positions. The crooked members of size at least four avoiding both number at most max(1,n−2−t). Indeed if there are at least two, their whole intersection is an arithmetic progression, since it is an intersection of pairwise intersections, and contains all t positions. Use the [fixed-pair theorem](../pairs/fixed-pair.md) on the board without c,u. Thus the short members together with those crooked members using neither position contribute at most n−1, also true in the pair case. The remaining charged count is bounded by the two-position estimate. Without the pair and with t≤1, the unrestricted estimate needs a reserve of only one.

For an additional option let B be the available budget after charging all the ordinary intervals and all nonordinary regulars of length at least four. A star through c costs at most 4n−14 crooked rows of all sizes. Choose a four-point or smaller witness avoiding c, assign each row to its first hit, and use the fixed-pair bound n−2−i at index i starting with zero. If the pair is present or t≥5, a witness of size at most four missing u necessarily contains c. Off c the star through u then costs at most 3n−12 on n−1 positions. At most three triples through c,u are regular, by the three choices of the middle term, and there is at most one pair. In the pair case the total additional cost is at most 7n−22. For t≥5 without a pair it is at most

    7n−23 + max(1,n−2−t).

Counting a regular ordinary triple here again is harmless. Hence if B≥7n−22 the only cases still needing a measured crooked estimate have at most min(n−1,max(4,8n−26−B)) shorter members. For lower budgets the original n−1 reserve is valid. This is quota in [range259.py](range259.py). When using a net estimate involving regular losses, this test takes B before those losses are reclaimed.

## Direct range check

The ordinary count equals AT−z−e. At step d≥2 all measured regulars have one residue and one common position. On a grid of at most v=ceil(n/d) terms the number of intervals of length at least four through a point is at most the sum of min(j,v+1−j) for j=4,...,v. Subtract these step allowances and AT−z−e from the target. Ordinary triples have already been counted, so using the full short reserve remains conservative.

For every board and exterior count enumerate all arms A≤T, by reflection. The original rectangle 0≤z≤min(zmax,(A−1)(T−1)), 0≤e≤AT−1 covers all cases since J is a union of intervals through p. A subrectangle uses upper bounds on z,e in every charge and the lower endpoints in the target. Discard only rectangles with no possible ordinary member. A failed estimate bisects the rectangle until reaching exact values. In [range259.py](range259.py) the alternative [matching calculation](match245.md) subtracts the unused nonordinary step allowances internally. It is applied either with the certified shorter-member reserve or to the case of at most one short member when the other case has already passed the two-position bound.

The following commands replay the two broad reductions on one local process. No other native modules are required.

    sh make258.sh
    python3 -IBu range258.py 21 58 0 28
    sh make241.sh
    sh make245.sh
    python3 -IBu range259.py 21 58 0 20

The first checks every n from 21 to 58 with k=h=4, J equal to the board and at most floor(n²/28) uncovered pairs in 7058 rectangles. The second covers all such cases with at most floor(n²/20) uncovered pairs in 15118 rectangles. See [range258-28.log](range258-28.log) and [range259-20.log](range259-20.log). These results are unconditional within the specified geometric region. They are not full-board conclusions for arbitrary families.
