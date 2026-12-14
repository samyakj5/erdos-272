# Multiple charges on one-break intervals

Assume the hypotheses of [span258.md](span258.md). In particular every position is missed by a member of size at most h and the measured crooked rows have size at least four. Write J for the nonempty union of actual ordinary intervals, p for a point common to them, A,T for the arm lengths including p, z for the number of uncovered cells and e for the number of covered absent cells. Upper bounds on z,e suffice. Use 4≤h≤10, h<n, 8≤n≤69 for the implementation, with M between 5 and 12. The argument below works on arbitrarily large boards with the same counting definitions.

## Charges per row

Write a crooked row of size L in increasing order. At every change of gap take the consecutive triple spanning the change. Also take each extension of this triple to the left along its first constant gap, and separately each extension to the right along its last constant gap. Stop when the gap changes again or the interval has M terms. Charge the endpoint pair of each interval taken. Every such interval has exactly one change of gap so the charges are distinct. If the runs of equal gap have lengths a₁,...,aᵣ in number of gaps, the untruncated number of charges is

    Σ_{i<r} (aᵢ+aᵢ₊₁−1) ≥ L−2.

Here r≥2, Σaᵢ=L−1 and each interior run has length at least one. If any extension was truncated, that boundary alone gives M−2 charges. Thus each row contributes at least min(M−2,L−2). For M=4 this is at least two.

A charged pair x<y at distance d cannot lie in any ordinary member. The internal test `poss` and rectangle bounds `mmax`, `tmax` are as in [span258.md](span258.md). For the consecutive unequal triple x<w<y we use a further necessary test. If x<p<y, put a=min(Q,p−x), b=min(Q,y−p), with Q the certified covered square side in that note. Every ordinary member inside the a by b rectangle from the origin must hit w. Thus if w<p the first min(a,p−w) rows are absent, costing at least min(a,p−w)b of e. If w≥p the reflected test applies. These are `central` and `candidate`. A charged triple of a row of size at least four has an additional adjacent term. It either continues the gap on one side or makes another unequal triple passing `candidate`. This is `extension`.

## Price of a fixed pair

A charge with q interior positions has the following trace or its reflection relative to x.

    {0,b,2b,...,qb,d},    q≥1,    qb<d,    (q+1)b≠d.

For q=1 call it a triple and use `candidate` and `extension`. For q≥2 the triple at its break must pass `candidate`. With b and orientation fixed there can be at most one row of the displayed type, over all q≥2. Two traces would be nested so their intersection on the interval would be crooked.

If two rows using this pair have a common interior position, their intersection on the interval is a progression of step d/t, with t≥2. For the displayed trace d/t is a multiple of b, since the first intermediate term is present. Thus D=d/b is integral, t divides D, and D−D/t≤q since the last intermediate term is present. Here D≥q+2, so t<D. Reflection gives the same intermediate positions. In particular no triple can participate. For a fixed b and orientation it is safe to use the largest feasible q to mark every possible shared position j d/t, 1≤j<t, for all such t. Call a type exceptional when it marks any position, and put δ=max(0,number of exceptional types−1).

On deleting at most δ rows, all remaining intersections have consecutive terms x,y, so the remainders off the full spacing-d lattice P(x,y) are pairwise disjoint. This gives the h+δ price unless the lattice meets every member of size at most h. It also gives the c+δ price for rows meeting a specified c-set disjoint from the lattice. The ordinary rectangle price `mmax` increases by δ. For a lattice consisting of x,y alone, each triple charge requires a different position outside the interval. This gives the same n−1−d restriction on triples as before.

For each q let c_q count candidate traces, with c₁ reduced by the triple bounds. Count once every interior position available in any trace. For each interior position marked by j types add max(0,j−1). Denote the resulting supply by W. Indeed, any position actually used by more than one charged row is marked in all their types, which are distinct. If a_q charges have q interior positions then Σ q a_q≤W and a_q≤c_q. Thus the number of charges is bounded by Σ c_q and also, for every 1≤r≤M−2, by

    floor((W+Σ_{q<r}(r−q)c_q)/r).

The accumulator `weighted` in [span272.cpp](span272.cpp) implements these inequalities. For M=5, q=2 allows only d=4b, t=2 and q=3 allows only d=6b, t=2. Only the midpoint can be shared. This is the special form in [span270.cpp](span270.cpp).

## Three possibilities for the shortest covering lattice

Write m=M−1. Among candidate pairs whose full lattice meets every member of size at most m, let s be the smallest lattice cardinality, truncated above at four. Use s=4 also when there is no such pair. A lattice contains at least two positions. Test s=2,3,4. When a lattice has fewer than s terms, a member of size at most m misses it. The multiplier at that pair is capped by m+δ. In `trim` this reduces the local basic price if m<h and caps its excess by max(0,m−h). Earlier trims persist as s increases. The special M=5 implementation uses only the zero excess, sufficient since h≥4.

In each case let T₂ and T_M be the total charge ceilings from the preceding argument with windows of sizes 4 and M. Use the simultaneous lattice weights of [span258.md](span258.md) separately on each. Write R=floor(T₂/2). For s<4 the measured rows of size at most m meet a fixed s-set. The rooted estimate from that note with basic price s+δ and the s greatest incident scores, divided by two, bounds their number. Take the smaller of it and R as R_s. For s=4 put R_s=R. Then the total number N of measured crooked rows satisfies

    N ≤ min(R, floor((T_M+(M−4)R_s)/(M−2))).

Indeed only rows of length at most m can contribute fewer than M−2, and even they contribute at least two. For a subclass through either of two specified positions take the minimum also with the appropriate two-position estimate from T₂. Finally maximize over s and every possible placement of J. This is `span272.bound(n,A,T,z,e,h,M)`, returning the unrestricted and the two-position ceilings. The proof does not use the global hull restriction of the separate regular calculation.

## Crooked projections only

[span264.cpp](span264.cpp) uses M=4 to count only measured rows with a crooked intersection with J. Each projection of size at least four pays at least twice, as above. A crooked projected triple pays once. Charge one extra unit for each such projected triple. The triples with the same endpoints are distinct and have pairwise disjoint remainders off the spacing-d lattice, without any δ loss. Each needs a true exterior term, so if the lattice misses all exterior positions at most o=n−|J| of them can occur at that pair. The lattice reaches the exterior exactly when its first term lies to the left of J or its last term lies to the right. For any valid local cap m on the number of ordinary charges, the augmented cap is therefore

    m + min(m, triple bound, o)   if the lattice misses the exterior,
    m + min(m, triple bound)      otherwise.

Apply this increasing function to the local upper bound and each conditional basic price before summing incident increases. For nonempty exterior the `extension` test is dropped since the additional term could lie outside J. If one of two specified roots lies outside J, the smaller of the two greatest incident scores can be reduced to at most the greatest score outside J. The earlier [span262.cpp](span262.cpp) omits the triple-center and extension checks. The range harness and its interpretation are recorded in [range262.md](range262.md).
