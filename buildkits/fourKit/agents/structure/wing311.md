# Witness order, regular compatibility and the second branch

This extends [wing305](wing305.md). The first-branch versions 307, 309, 310 and 312 use two witnesses meeting in two positions, with separate short-member cases. Versions 308, 311 and 313 instead cover both second-branch alternatives together, usually labelled j2 and j3 in logs. All require k=h=4 and assume 22≤n≤58 in the computational replays.

## The second branch

Here the family has no member of size below four. Every point has a four-point avoider. Two distinct four-point witnesses meet in one or three positions. Some pair meets in one. Indeed, if all intersections were triples, choose P+x and P+y with P a triple. Every other witness extends P or contains two points of P together with x,y. In the latter case there is no third extension of P, hence all witnesses are four-subsets of P∪{x,y}. Empty common intersection would require all five of these four-subsets. Then every triple on the five positions is an arithmetic progression, which is impossible. If all extend P, there is no avoider for a point of P.

Choose two witnesses {a}∪D and {a}∪E meeting in a, so D,E are disjoint triples. A four-point avoider V of a meets each of D,E in one or three positions, with any meeting of size three a progression. Charge the crooked rows through a via V, then the remaining rows by first hits in D and E. This costs at most

    4n−14 + (3n−12)+(3n−15)+(3n−18) = 13n−59.

At each nonordinary step d there are at most two regular witnesses of length four. Within one residue, starts of such members must differ by one or three steps. For three starts, the two successive differences would be odd and their sum even. Thus, if a residue offers b longer regular candidates and t four-term candidates, count at most b+min(t,2). Use this cap in every regular allowance and loss in the witness tests, including their initial hull calculations. The raw allowance used before locating p is the sum at d≥2 of the usual allowance for lengths at least five plus min(2,max(0,ceil(n/d)−3)).

For speed, for the witnesses with a fixed a, the code first bounds the off-a charge for a chosen D by the largest three values of S(y,D,1) for y outside D∪{a}. The actual E must use three such positions. Cap also by 9n−45. Only pairs where that would not settle the result need be formed. For each disjoint pair D,E the routine `full3` uses either list first, with the appropriate exclusions. The four-witness candidates V are then tested against the remaining charge and the regular loss. Extra work limits always yield a possible failure, not a certificate.

The separate dense ordinary estimates in [range311.py](range311.py) have two different budgets. The direct unrestricted double-charge bound of [span295](span295.md) counts crooked rows from length four and may therefore also take the regular witness cap of two per step. The angular and projected estimates [range262](range262.md) instead use measured length five in [match311.py](match311.py), leaving the ordinary count unchanged. Reserve n for **all** four-members, by the Gram argument of [rods](../algebra/rods.md). Indeed intersection of size three or equality is an equivalence relation by the overlap bound. The incidence Gram matrix equals the all-ones matrix plus twice the class block matrices plus the identity. It has full rank at most n. The reserve may pay some ordinary length-four members twice. The nonordinary regular allowance in this alternative is exactly the length-five allowance used in [pier262.cpp](pier262.cpp), with no additional regular credits. The two-charge estimate for the projection on J counts all crooked projections and remains valid when the measured length is raised.

## Joint regular loss

The initial single and joint losses use the hit tests of [wing305](wing305.md). For a remaining tuple of actual witnesses, the `tight` test also requires a regular candidate to meet each witness in a progression. For a regular witness the hit test alone suffices. For a crooked four-witness, discard any candidate containing a crooked triple of this witness. This is necessary since the full four-set is crooked and any smaller intersection containing that triple is also crooked. In the first branch where no witness meets P in one position, discard four-term regular candidates meeting P in just one.

Every pair of active steps has compatible residues modulo its greatest common divisor because the actual progressions meet. Thus there is a simultaneous residue choice modulo the active steps, by the generalized Chinese remainder theorem. For each q modulo 60, sum the largest remaining count per step d at any residue agreeing with q modulo gcd(d,60). Maximize over q. This is an upper bound even if some steps are absent, since one can lift the simultaneous active residue to an integer and reduce it modulo 60. The joint regular loss is the difference of the original hull allowance and this upper bound.

## Recursive choice of witnesses

For an actual tuple of three or four witnesses, let U denote the union, and suppose B⊆U is avoided by the crooked rows still to be counted. If some witness lies in B the remaining family is empty. Otherwise one may choose any x in U outside B, count the rows through x and then add the result for B∪{x}. Minimize this upper bound over x. This is the recursion in `Order`. At a root x:
* Use the general four-point-avoider price at x, or the raw 4(n−|B|)−14 on the smaller board. At most four partners remain and the board is large enough for the raw charge to be increasing.
* For each witness W missing x, use S(x,W minus B,|B|). One can also sum individually improved pair prices over the same partners. The classes need not be disjoint for that sum.

The individually improved pair estimate for x,y uses all known witnesses. If a known crooked witness W contains both anchors, any other row through them cannot contain z in W for which {x,y,z} is crooked. Its intersection with W would be that triple or all of W. Add these forbidden positions to B and allow one exceptional row for W itself if it avoids B. Write B′ for the enlarged set and m=n−|B′|. There are at most m−2 rows remaining through x,y.

For a witness W missing both anchors, every remaining row must hit W outside B′. A position z of that list used by two rows forces the minimal progression H through x,y,z into both. This H must avoid B′ and its intersection with every known witness must be empty or regular. Indeed if a row X contains H then H∩W′ is the intersection of H with X∩W′ when X differs from W′, and is H itself otherwise. Take all z passing the tests, and put P equal to the intersection of the corresponding H. This P is a progression containing both anchors if any position passed. Delete rows with a private hit in the list, charging a different list position for each. If no rows remain, the list size is an upper bound. Otherwise P lies in every remaining row and the deleted private positions are absent in them. The [fixed-pair theorem](../pairs/fixed-pair.md) on the smaller board with these positions deleted gives a total at most m−|P| before the earlier exceptions. The larger of this and the list size is used. When no position passed, the list size alone suffices. The ordinary prices and ordinary earlier-exclusion bounds may separately cap the whole pair class.

## Additional refinements

Versions 310 and 311 onward try further shifted choices of the compulsory interval C in [bridge305](bridge305.md). Each charge may use the best of the valid choices separately.

Versions 312 and 313 strengthen the covered absence test. Cells of length one or two are always absent. Those outside a witness's missing rectangle and certified covered by the product test consume a separate part of e before applying the rectangle test. In the three- or four-witness calculation all members have size at least four. For each row index add the largest right-prefix length ruled out by the length requirement or by missing a witness. Their sum is at most z+e. The part certified covered by the product test has sum at most e. Each unequal consecutive triple of a witness in J forces the full rectangle beyond its endpoints to be uncovered.

In the first-branch partial case the three selected witnesses have a single common position x. The previous unadjusted price then consists of `star[x]` plus the particular remaining prices. The fourth-witness calculation enumerates an actual four-point avoider of x, replaces that star price by its actual S charge, recomputes the regular loss, and if needed uses all four witnesses in the recursive test. The other three-witness cases have empty common intersection. The union sizes fit the twelve-position state bound. An overlarge state or a work limit cannot establish a pass.

## Replay

On top of the [files305 list](files305.txt), add `make311.sh`, `wing311.cpp`, `wing311.py`, `range311.py`, `match311.py`, `tasks311.py`. Run

    sh make311.sh
    python3 -IBu tasks311.py 55 53 52
    python3 -IBu range311.py 55 7 24

The task and arm conventions are exactly those in wing305, with the second-branch raw allowance and cutoff. A later first-branch rerun, for instance, takes `make312.sh`, `wing312.cpp`, `wing312.py`, `range312.py` and uses the original task generator.

    sh make312.sh
    python3 -IBu range312.py 55 7 24
