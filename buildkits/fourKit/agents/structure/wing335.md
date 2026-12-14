# Mandatory positions, a unique triple, and compatible residues

These refinements continue [wing328](wing328.md). Versions 330, 332 and 334 are for the first branch. Versions 331, 333 and 335 cover the two alternatives in the second branch together. All retain k=h=4 and 22≤n≤58.

## An occupied progression, versions 330 and 331

Fix the anchor pair x,y. For every other position v let Hᵥ be its minimal progression together with the anchors. Reserve the following positions:

* x,y,
* all possible first exterior extension positions from [bridge305](bridge305.md),
* the interior marks of all possible multiple-ray rows constructed in [wing328](wing328.md).

Write s(v) for the number of points in Hᵥ outside this reserve. Fix a positive integer q, and let O consist of the anchors and all v with s(v)<q. Suppose an actual ordinary member disjoint from O, of length at most w, must exist.

If no row spans any v outside O, each crooked row in the pair class hits this ordinary member in a private position. Thus their number is at most w. Otherwise some row contains an Hᵥ with s(v)≥q. The positions in that progression cannot be private unspanned payments in any row. There are at least q such positions outside the reserve, and thus in addition to all occupied marks already subtracted in earlier bounds.

For the single-payment estimate start with n−2 slots. Each multiple-ray fully spanned row can use its interior mark, and the first member of each extension group can use the first extension mark. The remaining group allowances cost at most

    sum over divisors d>1 of g of (ω(d)−1)([x≥d]+[n−1−y≥d]).

Add this to n−2 and subtract q. Use the maximum with w. In any of the doubled prices based on n−2 private slots, one may similarly subtract q before halving, still taking the maximum with w. The new improvement is used in the total price, not subtracted a second time from the smaller-board price.

The calculation `forcedWindows` finds w. For each obstacle O the avoiding cells are the rectangle of dimensions i,j given by the nearest distances to p. For each row r=1,...,i, at most min(j,max(0,w−r+1)) columns yield length at most w. These are exactly the columns counted. Among them the first max(0,T−floor(z/(A−r+1))) are certified covered, truncated to the row length. If the total count exceeds z+e, or the covered count exceeds e, the required actual interval exists. The routine can use any of the successful q,w combinations independently.

## A unique shortest triple, version 332

Reserve one for the triple T. All measured crooked rows have size at least four. Every point of T has an actual four-point avoider. For points outside T only the raw four-point rate, or the witness T itself, can be used without another known avoider.

First suppose a witness W meets T in a pair P. Write D=T minus P and E=W minus P. The partial and twin alternatives of [wing305](wing305.md) hold verbatim. A twin avoider missing P must contain the point of D and hit E. A partial witness through one point of P can be used after charging that point. In the enumeration the common element requiring a fourth witness in a surviving partial configuration is always in T, so it has a four-point avoider.

The remaining case has every four-witness meeting T once. Take such a witness W, call its common point a, and write D=T minus a and E=W minus a. A four-point avoider V of a must meet D once and must hit E. It is among the candidates indexed by a choice of one point in each list. Charge the rows through a by V and the rest by first hits on D,E. The single and joint losses, iterative orders and regular compatibility tests need no other change. For the combined tests the required shortest member is now of size three. Distinct from T, a four-member containing all of T is not needed in this enumeration: one may initially choose a four-member avoiding any point of T, and all avoiders of points in T meet it in at most two. Thus even if T is itself regular and contained in other four-members, the two cases suffice. The one-hit restriction applies to four-point avoiders of a point of T.

The code decrements the budget once before this calculation and restores it afterwards. It keeps the earlier, separate pair and multiple-triple tests on the unrestricted pair prices. On a point outside T the recursive tests may use the raw four-avoider price since T is an actual shorter avoider. They may not assume an actual four-avoider there.

## Choosing the common point, version 333

In the second branch take three actual four-witnesses with empty common intersection as in [wing311](wing311.md). At least one pair meets in one point. Among all such pairs in the triple choose one whose intersection point a minimizes (opt[a],a) lexicographically. We may do this even though the prices depend on all retained candidates, since those prices are fixed before we enumerate the triple.

Let the initial witnesses be a+D and a+E and let V be the third one. It misses a and hits D and E in one or three positions each. At least one hit is a singleton. For a singleton hit x in D the pair a+D,V has common point x, and a+E is a known avoider of x. Thus `bound3` applied to either of that pair of witnesses plus the star price at x must exceed the target. The star price is bounded by S(x,a+E,0) and by the general star price. One may deduct the known regular loss once or use the corresponding opt bound. The same applies at E. With a triple hit the triple must be regular. This proves the indexing and pruning in `pairtest` and `check`. When a `high3` entry is set to zero by a preliminary test, the raw 9n−45 cost outside that point together with the star and the known loss already gives the required result.

In this branch, cells of length one, two and three are absent. Nonordinary regular four-candidates meeting any mandatory witness in exactly two points are impossible. On the bitsets, a nonempty intersection with such a candidate must be odd or all four.

## Joint phase tests, versions 334 and 335

All actual progressions of one step d spanning p in a fixed residue j have the same nearest terms to p. Thus they all miss the same rectangle, obtained from the two directed distances modulo d truncated at A,T. If the necessary vacancy test fails the residue contributes nothing. For a known witness missing an i by j rectangle, and a progression missing a u by v rectangle, require also

    ij+uv−min(i,u)min(j,v) ≤ z+e.

The routine `phase` combines this with the stricter intersection tests of wing311, then computes the simultaneous residue bound there using modulus 12. This gives a lower bound on the regular loss, including in the initial pruning of single witnesses. The stronger modulus-60 test remains available at later stages. All raw upper allowances are unchanged.

## Replay

Use the dependencies and job conventions of wing328, changing the pair of version numbers to 334 and 335. For example

    sh make334.sh
    sh make335.sh
    python3 -IBu range334.py 42 6 18
    python3 -IBu range335.py 42 6 18
