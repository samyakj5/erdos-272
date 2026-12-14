# Conditional private positions and smaller short classes

The hypotheses of [wing339](wing339.md) apply throughout. Versions 340 and 342 cover the first branch. Versions 341, 343, 345 cover the two remaining alternatives together. Use [cover340.hpp](cover340.hpp) in place of the earlier header. The task lists and arm conventions are unchanged.

## Conditioning on excluded labels, versions 340 and 341

Use the divisor ideal and single free label argument of [keystone](../../independent/keystone.md) for a crooked subfamily of minimum size k through anchors x,y. A payment not using two private points or the divisor-ideal allowance must be an actual set P∪{v} with P a progression containing x,y of length at least k−1. Call v its mark. The header retains all marks passing the necessary tests on the ordinary geometry. For a mark v let Mᵥ be the intersection of its candidate progressions P, and Uᵥ their union.

Let B be a set of excluded positions. Remove v if v belongs to B or Mᵥ meets B. Also if a mandatory witness W misses both anchors, delete v when W misses Uᵥ∪{v}. Such a mark has no possible realizing member. These tests are implemented by transposed bitsets `mand` and `reach`, indexed by an excluded position or a witness position. The procedure `tied` uses exclusions only, `addcost` and `joincost` make successive first-hit choices, and `Order.price` also uses the witnesses.

Let O be the non-anchor positions never available as private unspanned positions because they complete the anchors to an arithmetic triple, or are in the ordinary union through those anchors. For each divisor ideal I use a set A(I) consisting of its internal rays without the anchors and all potential first extension marks of its eligible groups. Let b(I) be twice the number of eligible minimal missing orders plus twice the multiplicity allowance for each eligible extension group with room. For each pair, `base` is the maximum over I of

    n−2+b(I)−|A(I)∪O|.

Write m for the number of marks left after deleting O and the preceding exclusions. Then

    2N ≤ base − |B minus O| + m.

To verify this, use the ideal realized by the exceptional rows. Its internal marks and the first extension marks of all nonempty groups cannot lie in B. Hence the unspanned positions exclude both those marks and B∪O, with the stated subtraction for B. Adding a first extension mark of an empty eligible group to A(I) loses at most one, absorbed by the allowance of at least two for that group. This is the doubled charge of keystone with the conditional marks. The result is independent of the earlier price retained from the same header, so their minimum suffices.

For the small-family case on branch two use the marks for k=5 and charge all shorter members separately. In the other cases use k=4. In branch one the pair and multiple-triple cases are still first treated with prices valid below length four.

## Multiple short members, version 342

Call the two positions in all short members a,b. They each have a four-point avoider. When the previous pair or multiple-triple estimate is inconclusive, use the following refinements.

If there is a pair, all members hit it. The crooked rows through both points are charged by the unrestricted pair estimate. Crooked rows containing just one of a,b have size at least four and can be charged by their corresponding partial prices, since any avoider of one contains the other. The partial price can take the smaller of the old value and the maximum over actual candidate lists of the new conditional charge with the other root excluded. Reserve at most four short regulars including the pair.

Suppose instead there are at least two triples {a,b,x}, {a,b,y} and no pair. Enumerate the distinct possible extensions x,y satisfying the ordinary geometry. A crooked triple cannot be contained in an ordinary interval. The two triples give a simultaneous regular loss. Off a,b every member contains x,y.

* If no four-point witness misses both a,b, charge through both as in the pair case. Reserve the number of possible regular triple extensions. Off a,b the minimum length is five so the price through x,y may take the length-five bound, and separately the conditional bound with a,b excluded.
* If some four-witness V misses both a,b, it must contain every triple extension. Thus there are at most four triples, and at most the number of retained extension labels. Reserve their number and charge only crooked members of size at least four. The measured through classes can be capped by the joint price of a,b or charged via V in either order. The ordinary and nonordinary tests use the two triples and V. If necessary apply the recursive witness order. Only points in both triples are assumed to possess a four-avoider. At a point outside their intersection some triple is an avoider, allowing the raw four-partner bound.

The two cases are tested in `narrow`. In particular an unrestricted through-both price is used where arbitrarily many crooked triples could occur. The remaining unique-triple and no-short-member arguments are those of wing335.

## Averaging the singleton hits, versions 343 and 345

In the large-family first alternative of wing339 fix D={d,e,f} and witnesses X=d+K, Y=e+L meeting D once. Here K,L are triples. In the two orders d,e,f and e,d,f, assign the last through class to X in the former and Y in the latter. The sum of the two through estimates is bounded by A(X)+A(Y), where

    A(X) = S(e,X,0) + S(e,K,1) + S(f,K,2)

with the indicated prior exclusions d and then d,e. Swap d,e and K,L for A(Y). The last two terms can use the conditional first-hit prices. In version 345 the first term may instead charge the pair d,e and then S(e,K,1), using the improved second term.

The sets K,L must share some position t since X,Y intersect. Thus maximize both contributions at a common t. For a known lower bound q on regular loss, and the single-witness loss v(X), deduct at least max(q,v(X)) from A(X), and likewise at Y. This is valid because the through estimates sum two orderings and may deduct twice the actual common loss. For each t one may use the minimum of the corresponding raw maximum less q and the maximum already reduced by the witness loss.

Every singleton hit misses the two known extension labels of D. The enumerator can either ignore those exclusions or use them. Version 345 explicitly checks the remaining possible X,Y at a common hit t, with odd regular intersection, the simultaneous regular loss for the four witnesses, and the recursive first-hit ordering. The other large-family alternative uses conditional prices for two disjoint triples and their extension pairs and checks the four simultaneous witnesses when necessary. If the large-family proof is inconclusive a success still requires the full original second-branch check.

## Replay

For example, use the ordinary prerequisites of wing335 and the header cover340.hpp.

    sh make342.sh
    sh make345.sh
    python3 -IBu range342.py 32 4 14
    python3 -IBu range345.py 32 4 14

Versions 340, 341 and 343 use the same header. Diagnostics beginning with trace run the corresponding driver with individual trials printed. In particular an individual trial failure for a rectangle may be followed by successful subdivision or an independent angular test. A complete PASS line for an arm is required.
