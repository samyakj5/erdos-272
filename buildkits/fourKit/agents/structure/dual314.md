# A two-position payment for longer crooked rows

This supplements [bridge305.md](bridge305.md) and uses its notation F(x,y), g=y−x for a fixed pair x<y. It requires only the intersection hypothesis, a lower bound on the sizes of the crooked rows being counted and an actual ordinary member I known to contain [a,b]. The other bounds and the witness enumeration are independent of this argument.

For each board position v distinct from x,y let H_v be the minimal progression through x,y,v. Its step is d_v=gcd(g,|v−x|). Call v good for this estimate when H_v has at least two terms in [a,b]. Write D for the distinct d_v of the good positions and t for the number of positions which are not good, excluding x,y. Let m be the number of board positions outside [a,b] other than x,y.

If every counted crooked row contains the pair x,y and has size at least L≥4, then whenever t≤L−4 the number N of counted rows satisfies

    2N ≤ n−2 + m + 2F(x,y) + Σ_{d∈D} (τ(d)−1).                  (1)

Indeed every unspanned position is private among rows through x,y. Each row with at least two unspanned positions contributes at least two to this payment. There are at most n−2 private payments in all. Fully spanned rows number at most F(x,y), by bridge305. Rows with one unspanned position outside [a,b] number at most m.

For a row X with just one unspanned position and with that position in [a,b], at least L−3 additional positions other than the anchors are spanned. Thus there is some good spanned v. In particular H_v⊆X. Its intersection with [a,b] contains consecutive terms of step d_v=d. The trace X∩I is a progression with step s dividing d. It cannot have step d, for in that case the trace would join H_v and every position of the trace would be spanned.

Fix d and a proper divisor s. If two such rows existed, the two progressions H_v for them would have two common terms of step d in [a,b]. To see this, both progressions are segments of the same lattice containing x,y. If the segment from x to y already contributes two terms to [a,b], these suffice. Otherwise the extra terms needed by either progression must lie on the same side of this segment. Indeed if [a,b] contained a lattice position on both exterior sides, it would contain x,y. Taking the shorter extension on that side gives two common terms. Both traces contain all intervening s-spaced positions between these terms. The intersection of the two rows is a progression through x,y with step s, since it contains consecutive s-spaced terms and is restricted on I to the two traces of that step. It joins both traces, so every position of either trace is spanned in its row. This contradiction proves the last term in (1). Adding the payments proves the inequality.

## Implementation

In [wing314.cpp](wing314.cpp) and [wing315.cpp](wing315.cpp), call `grid()`, `setup()`, then `dual()`. Ordinary rectangles with (a−L₀+1)(R₀−b+1)>z guarantee some actual I covering [a,b], where J=[L₀,R₀]. For each left truncation the loop tries the smallest sufficient right truncation and omits repetitions of that right truncation. All choices give independent upper bounds. The array `cap` is updated with (1) at L=4, and `cap5` holds the additional L=5 alternative. The latter is not needed for the main k=h=4 calculation. Early skips merely retain a previous bound.

Only the number of rows is bounded here. For the first branch of [wing305.md](wing305.md), a pair or multiple triples are still treated before calling `dual`, since that calculation can charge crooked triples. In the case of one triple, reserve one for that member and use (1) only on the remaining crooked rows. In the absence of short rows, the length constraint is automatic. The other witness improvements in [wing311.md](wing311.md) are unchanged.

For j1 use the original `tasks305.py` with `range314.py` after `sh make314.sh`. For j2 and j3 together use `tasks311.py` with `range315.py` after `sh make315.sh`. The usual earlier imports must be built as in wing305 and wing311.
