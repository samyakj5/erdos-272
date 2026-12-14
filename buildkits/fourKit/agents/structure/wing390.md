# A triangle of four-member witnesses

This is the odd-intersection case with k=h=4 from [wing311](wing311.md). We continue [wing335](wing335.md), [wing339](wing339.md), [wing345](wing345.md) and [wing364](wing364.md), including their regular and fixed-pair estimates. The second and third alternatives are covered together. The version 390 files are [wing390.cpp](wing390.cpp), [cover384.hpp](cover384.hpp), [wing390.py](wing390.py) and [range390.py](range390.py). Build with `sh make390.sh`. The ordinary range driver and task list follow the conventions of versions 311 and 345. For instance `python3 -IBu tasks311.py 30` lists the arguments to `python3 -IBu range390.py`. The task list requires the no-ordinary case to follow from the nominal allowance. This holds from 30 through 36. See the end of this note for smaller boards.

## Setting and prices

Every member has at least four points. Every position has a four-member avoiding it. Distinct four-members meet in one or three positions, with every three-point intersection an arithmetic progression. The large-family argument of wing339 and wing345 applies unchanged if there are more than thirteen four-members. When it succeeds, reserve thirteen for all four-members in the complementary small-family calculation and charge only members of size at least five, retaining the full ordinary allowance as an overestimate. When the separate large test fails in version 390, run the same general calculation charging all crooked members of size at least four and retaining the old full nonordinary allowance. In any of these estimates a finite cap on the work causes the affected test to report no certificate. The combined driver may subdivide or switch to another complete test.

Write K for the minimum charged size, either four or five. Use the direct [fixed-pair count](../pairs/gap22/paircost/README.md) as well as the earlier estimates. If i positions have been excluded, each fixed-pair class may use at most

    max(0,n−K+1−i+δ)

where δ is at most one, and is zero unless the required positions in that count survive all known exclusions. The table optfee takes this bound with just the number i, the old unconditional cap and the earlier doubled price reduced by i before halving. It suffices to count first hits in increasing order. The procedure tied also knows the excluded set itself and can reject an exceptional configuration with a required position there.

## Classification and direct counts

By wing311 there are two four-members meeting in a singleton and a third four-member avoiding that singleton. These three have empty intersection. If two meet in a triple D then they are D+a and D+b, while the third is {a,b}∪K′ with K′ a pair disjoint from D∪{a,b}. The routine chord first charges the pair a,b. Through exactly one of a,b charge first hits in D with the other point excluded. Off a,b charge first hits in the two lists K′ and D. All three selected four-members are among the generated candidates.

Otherwise the three intersection points a,b,c are distinct and the three witnesses have the form

    {a,b}∪D,   {a,c}∪E,   {b,c}∪F

with disjoint pairs D,E,F off the three intersection points. Take a<b<c. Assign the rows containing both a and b to their pair. Then charge a,c off b and b,c off a. For a row meeting {a,b,c} in just c charge first hits in D with both a and b excluded. Likewise charge through just b on E and through just a on F. Each of the three arm scores consists of a pair charge and the corresponding opposite singleton charge.

There is a further deduction when the leading four-member, say W={a,b}∪D, is crooked. If d in D gives a crooked triple {a,b,d}, no other actual row can contain this triple. Indeed its intersection with W would be that triple or all of W. Remove every such d when charging the pair a,b. Add one for W itself when the minimum measured length is four. The old unrestricted charge is also available.

Every remaining row avoids a,b,c and hits each of D,E,F. One can charge first hits in any two of these lists with three positions already excluded. There is also a simultaneous estimate. For chosen first hits x,y in two lists, charge first hits z in the third. If at least two rows have the resulting triple x,y,z, every such row contains the minimal progression H spanning these three points. This follows from intersecting it with another such row. If H meets a prior exclusion, at most one row is possible. Otherwise with i prior exclusions the [common progression theorem](../pairs/fixed-pair.md) gives at most n−i−|H| for two or more rows. Ordinary pair prices with three prior exclusions also apply to every pair of the triple. The function gather adds these bounds in either order of the two choices of z and can keep the fixed x,y bound as well.

The three arm lists can be permuted and sorted by decreasing raw score. The three lists of disjoint pairs always play symmetric roles in the off-core estimate. One can subtract the loss of a single selected witness, the maximum of several single losses, or a joint loss, once from the sum of all charges. This justifies the early exits in core. In particular an upper bound for the four cross charges is 4(n−K+2)−16 since the prior exclusion counts are 3,4,4,5. If p_i is the largest optfee with i exclusions, both the triangle and chord charges are at most

    p₀+2p₁+3p₂+4p₃+2p₄+(n−K−3).

The final term bounds p₅. For the chord the two size-three lists off one root have prior counts 1,2,3 each, and the two by three list off both has counts 2,3,4,3,4,5. For the triangle the three core pairs use 0,1,1 exclusions and the three remaining arms use 2,3 each. These estimates remain valid with no assumptions about the other four-members.

## Simultaneous mandatory positions

The refinements below are used also by other versions after 365. Let x,y be the two charged points, B the excluded positions and W the selected four-members. A position in a charged row is spanned when it lies in some progression of the row through x,y. Otherwise it is unspanned and cannot occur in another row of this class. Use the doubled count of wing364 for the actual divisor ideal I of the class, its spanned occupancy M(I), its allowance b(I), and the obstacles O in that note. The only extra units are for rows H+v with H a progression through the pair, length at least K−1, and v unspanned.

If a selected W misses both x,y, every row in this class hits W outside B. Unless the class size is at most |W outside B|, some such hit t is spanned in some charged row. Its minimal progression through x,y avoids B. This progression intersects each selected four-member in a progression or the empty set, because it is a progression inside an actual row, including the possibility that this row is itself the witness. This condition is also necessary whenever we charge a single marked row H+v. The part of the compulsory progression strictly between x and y must lie in the interior of I. Every position on a compulsory progression is unavailable as an unspanned payment anywhere in the class.

The routine paid tries one such compulsory progression per disjoint witness, taking the union of their new occupied positions. Subsets dominate supersets for an upper bound. If the union list grows too large the old charge is retained. For each actual union E the doubled upper bound is

    n−2+b(I)−|M(I)∪B∪O∪E| + number of feasible marks outside this union.

As in wing364 adding fictitious first extension marks costs at most two units per new position, paid by the corresponding allowance. The upper bound is compared with the small-class alternative above. One can separately remove all positions forming a crooked triple with the pair inside a mandatory crooked four-member, adding the number of such measured witnesses just once each.

The routine fine independently enumerates possible single-mark progressions H and their labels. H must meet each witness regularly or miss it, and H+v must meet it in a nonempty progression unless identical to it. If H+v has size four a two-point intersection is forbidden. Omit candidates hitting B. For each ideal, feasible labels are the union of the lists at orders belonging to the ideal. Either no such row occurs, or at least one H is present, in which case all positions of this H are also occupied. Maximize over the two alternatives and the choices of H. The limited catalogue falls back to the prior bound if full.

Finally suppose the present upper bound on the measured crooked count is q and the goal at full regular allowance is g. A counterexample requires regular loss at most q−g−1. Each possible marked row H+v can therefore be retained only if its addition to the known witnesses meets this loss limit. The calculation legal requires all allowed progressions to hit H+v, and can use the four-member test when its size is four. It uses the same residue maximum as tight. It also tests simultaneous ordinary compatibility. Repeating with a smaller q is valid by induction. The catalogues and single-mark tests are cleared by a fresh generation number on each pass.

## Simultaneous ordinary compatibility

For arm lengths A,T, covered rectangle positions (i,j) represent the interval from p−i to p+j, with i,j starting at zero. Both coordinate axes are covered since the true ordinary union has both stated endpoints. If z₀ is a lower bound on uncovered count then any covered cell must satisfy ij≤(A−1)(T−1)−z₀. In particular if a candidate has no term on the left arm including p then the interval attaining the left endpoint must reach its nearest term on the right, and conversely. This is the stronger vacancy test.

Each consecutive crooked triple in the ordinary union of a selected member forces every cell covering its endpoints to be uncovered. A same-arm triple is impossible since the corresponding arm is covered. In row i let h_i be the number of forced uncovered cells in its right suffix from the union of these rectangles. Let gap_i be the largest initial width forced absent by a witness missed there or by a length below four. At least min(T,h_i+gap_i) cells in this row are missing. If s is the sum of h on preceding rows and z is the upper bound on total uncovered cells, at least max(1,T−floor((z−s)/(A−i))) initial cells are covered by monotonicity. Intersect these with the missing prefix for the covered-missing charge. The number of possible ordinary members per row is at most the number of cells outside the missing prefix and forced suffix that meet the product limit above. Sum this and compare with the required ordinary count. A rejected collection cannot occur.

## Empty ordinary union

For 23 through 26 the empty case was checked using [wing391](wing391.cpp), [cover391.hpp](cover391.hpp) and [sparse391.py](sparse391.py). Run `sh make391.sh` then `python3 -IBu sparse391.py N 0` for each N. The logs are sparse391_23.log through sparse391_26.log. This reserves zero ordinary members. It embeds the pivot in the full board, disables all obligatory ordinary cover and compatibility tests and allows every row with hull covering p. The doubled price still excludes positions forming arithmetic triples with the anchors. The pivot ranges from the first position through the midpoint by reflection.

For 27 through 36, in the small-family case the initial singleton intersection and avoider charge of wing311 uses four partner lists. Apply the minimum-five direct price to each list in increasing distance from its anchor. By the ordered first-hit argument in the fixed-pair count there is at most one exceptional unit per list on this range. The total of prior counts is 33, so the measured crooked charge is at most 13(n−4)−33+4=13n−81. Add thirteen for the four-members and the regular bound reg5(n) of range390. In the large-family case add the raw 11n−46 to regular(n) of range390. Both totals are at most binom(n,2)+ceil(n/4) on this range. From 30 through 36 even the nominal threshold 13n−59+regular(n) suffices.
