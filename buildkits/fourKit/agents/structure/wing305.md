# Short witnesses when both avoiding lengths are four

This is the first branch of [tight.md](../algebra/tight.md), in its exact k=h=4 case. Either a short member of size below four is present, or there are two four-point members meeting in two points. We charge every crooked member, including crooked triples. Define a witness to be an actual four-point member.

Use [bridge305.md](bridge305.md) for the fixed-pair prices and [range262.md](range262.md) for the ordinary chart. Reflect the board and choose a global integer pivot p in the common intersection of the hulls of all family members, so A≤T. There are exactly AT−z−e ordinary members of length at least three. All other regular members are covered by a step-d allowance for d≥2 and length at least four, and the explicit short reserve below.

## Root charges

There are distinct positions c,u contained in every member of size less than four. In particular no singleton is possible. There is at most one pair. All triples have the form {c,u,v}, of which at most three can be regular. Every position admits an avoiding member of size at most four. In particular every position of a unique shortest triple, or of the common pair of two triples, has a four-point avoider. If the minimum size is four then every point has such an avoider.

Write S(x,E,k) for the cost of the crooked rows containing x, hitting the list E, and avoiding k specified earlier positions separate from x and E. Assign rows to their first hit in E. At zero-based index j with hit y use

    min(n−2−k−j, cap[x][y]).

The first bound is the [fixed-pair theorem](../pairs/fixed-pair.md) on the remaining board, and the second is [bridge305.md](bridge305.md). The implementation sorts by increasing cap. If E is an avoider of x this pays the whole class. For |E|=4 and k=0 the raw price is 4n−14. For rows hitting two disjoint lists, enumerate first hits in one, paying the S charge against the second list with the previous hits excluded. Either list may be first and the code may minimize over orders. For two lists of length two with two prior exclusions this costs 4n−20.

## Total cost before geometric savings

For two witnesses W₁=P∪D, W₂=P∪E with P,D,E disjoint pairs, first charge the stars at the two positions of P. Off P charge the rows hitting both D,E. This gives the raw upper bound

    (4n−14)+(4n−18)+(4n−20) = 12n−52.

The short cases are cheaper.

* With a pair {a,b}, every row hits a or b. Charge those containing both at the pair, then those hitting only one using an avoider with the other root removed and excluded. The total with at most four short regular members is at most 7n−22.
* With at least two triples and no pair, take T₁={a,b,x}, T₂={a,b,y}. Charge through a,b as before and off both through x,y with two exclusions. The total with at most three short regulars is at most 9n−33.
* With a single triple T and no pair, choose a four-point avoider of a position of T. It meets T in one or two points. For two, take the same two stars as in the main case and charge the remainder through two lists of sizes one and two, with two previous exclusions. For one, charge the star at the common position then use the two remaining triple positions against the three remaining witness positions. Either way the total including the single short member is at most 10n−40.

Using all possibly short regulars in addition to the ordinary count is conservative because an ordinary triple is already included. Each displayed raw upper bound is at most 12n−52.

## Candidate witness tests

Let B be binom(n,2)+ceil(n/4). For each possible left endpoint of J, calculate H, the sum over steps d≥2 of the largest number of length-at-least-four progressions spanning p in one residue. This is the hull allowance of range262. Put

    goal = B−H−AT+lz+le

for lower bounds lz,le on z,e. For any list of selected actual members, recompute this allowance with only progressions hitting all of them. The reduction from H is their loss. This is valid even if a selected member is itself one of the regular progressions. Smaller regular counts increase the permissible charge. Iterating over residues of any one mandatory member suffices since every actual progression hits it. A loss computation can stop as soon as its nonnegative partial sum suffices for a tested inequality.

Generate the four-tuples a<b<c<d whose hull contains p. The consecutive triples a,b,c and b,c,d can have unequal gaps only if their endpoint pairs are uncovered or outside J. Indeed an ordinary member covering those endpoints forces the triple trace there to be regular. For a selected member let i,j be the distances to the nearest positions on either side of p, truncated at A,T, with a hit at p giving zero. The i by j rectangle of potential ordinary intervals misses the member. Thus it is absent. In the basic test `vac`, ij≤z+e. If q=ij−e>0 the rectangle must have at least q uncovered cells. Their upward closure outside it adds at least

    (A−i)(T−j)+(A−i)d+(T−j)h

cells if there are h active rows and d active columns. Minimize using 1≤h≤i and d=ceil(q/h)≤j. This is a necessary condition using upper z,e. A tuple failing any necessary condition cannot occur. A tuple with loss at least 12n−52−goal also cannot occur in a counterexample. This last test justifies using only the retained four-point candidates for the rest of the proof. There must be some four-member since the largest minimum avoiding size is four.

## Pair of common positions

Take P={a,b} and two witnesses with that intersection. There are two exhaustive alternatives.

1. A witness contains b but misses a, or the same with a and b exchanged. Charge through b using an avoider of b, and through a off b using the partial witness after removing b. Then charge outside P as above.
2. Every witness contains both or neither. Some witness V misses P. Charge both stars using V in either order. The witness V must hit both D and E.

Thus the following arrays all give valid upper bounds. `star[x]` maximizes S(x,V,0) over retained V avoiding x, and `opt[x]` maximizes that value less the loss of V, with zero also allowed. `part0[a][b]` and `part[a][b]` do the corresponding maximizations for S(a,V minus b,1) with b in V and a not in V. For the second alternative, `through` computes

    C(V) = min(S(a,V,0)+S(b,V,1), S(b,V,0)+S(a,V,1)).

It tabulates largest raw and loss-adjusted values, including versions restricted to V containing specified x,y. The restricted arrays `bestp` and `base` need only store entries with C(V)−loss(V) strictly above a target threshold, because lesser entries already meet the target even at the worst raw cost outside P.

For the first alternative, use the smaller of star[b]+part[a][b] and opt[b]+part0[a][b], and the corresponding swapped price. Either bound takes exactly one loss. For the second, select one hit x in D and y in E. The relevant restricted maximum suffices. The program can also subtract the loss of the two primary witnesses from a raw bound. It takes the minimum of independently valid estimates, without adding the same loss twice. For final exceptions it enumerates the possible partial witness or V, computes the loss jointly for the three selected witnesses and compares the resulting charges. Where a partial witness contains two positions of D or E together with b, their triple must be regular. Work limits return an unresolved test, never a pass.

The analogous choices for two triples use the same stars and order. The second alternative now requires V to contain both x,y. For a triple meeting a witness in two positions, V must contain the remaining triple position and hit the two remaining witness positions. For a triple meeting a witness in just one position the code `onetriple` tests every position in the witness as the common one, and every two additional triple positions off the witness. All witness losses, raw bounds and list charges have the same meaning. These are precisely the tests in `scarce`, `twotriple`, `onetriple` and `shortrows` in [wing305.cpp](wing305.cpp).

## Replay

The driver [range305.py](range305.py) can discharge a rectangle by the earlier unrestricted [span295](span295.md) or [range262](range262.md) estimates. The restriction on o in the angular estimate and its choice of upper z,e are unchanged. The direct witness calculation otherwise treats every position of J in the board, using reflection when A=T. All candidate and price calculations use upper z,e, and only the lower endpoints enter the goal. A failed rectangle splits into two subrectangles until resolved or a failed singleton is reported.

Build from the files in [files305.txt](files305.txt).

    for k in 245 262 264 290 295 305
    do
        sh make$k.sh
    done
    python3 -IBu tasks305.py 57
    python3 -IBu range305.py 57 7 15 25

The task generator lists n,o and the first and last A requiring checks. Every skipped arm is already settled by the raw 12n−52 inequality using the hull allowance. It also verifies the raw inequality with no ordinary member. Restrict to 22≤n≤58. The largest four-candidate count is binom(58,4)=424270, the count per fixed pair is at most binom(56,2)=1540 and at most 225 progressions of one nonordinary step and residue can span p, leaving the fixed-size buffers sufficient. The code requires one process per simultaneous calculation since its workspace is static.
