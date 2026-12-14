# Sharper multiple charges on all boards

Continue with [span258.md](span258.md) and [span270.md](span270.md). The direct theorem applies for any h≥4 with h<n, where every position has a witness of size at most h omitting it. The compiled implementation [span284.cpp](span284.cpp) permits 8≤n≤64, 4≤h≤10 and 5≤M≤12. The measured rows are all crooked members of size at least four. Every position and bound below refers to the full board unless a projection is explicitly indicated. For the numerical range result k=h=4.

## Which positions can be repeated?

At a charged pair x<y of distance d, write P for the full spacing-d lattice. A common position w of two charging rows lies on P unless the two rows have a shared position strictly between x and y. In that exceptional case the common progression has step d/t with t≥2, and every nonzero residue of w−x modulo d that occurs in that progression occurs also strictly inside the interval. By the trace argument of span270, **two distinct types mark that residue**. Let Q′ consist of P and every position with a residue marked by at least two types. If δ=0 no common positions off P are possible. Thus all remainders outside Q′ are disjoint even before deleting any exceptional row.

Write U for the upper bound on the multiplicity of this pair, already reduced when necessary by a short witness disjoint from P, and B=min(U,h+δ). As before any charge above B requires P to hit all members of size at most h. Now any charge above min(B,h) also requires Q′ to hit all those members. Put the fee B−min(B,h) on Q′ and the fee U−B on P. The simultaneous weight method of span258 applies to this list of weighted sets. Its proof only uses incidences and the fact that every charged extra set must hit all the short members. It works equally for sets that are not arithmetic progressions. The code also takes the original estimate which leaves the Q′ fee in the basic price. Either way only the z largest internal basic prices are needed. The different truncations of the remaining P fee move its excess into the basic price, preserving an upper bound.

For windows of size four the only possible extra residue is the midpoint, and δ≤1. For counting rows that meet a specified c-set, c=2 or 3, put the basic price at min(B,c). A price increase up to min(B,c+δ) requires a contact with the midpoint residue or P. The rest up to B requires a contact with P. This accounts for the two incident increments in rooted. The charge above B at an incident P uses the simultaneous estimate C_h of span258. Thus summing the c highest position scores is safe. If the c-set is known to be a candidate lattice, maximize the sum only over such lattices. An empty list then makes the case impossible.

In this paragraph B after a trim always suffices for the rooted calculation. Specifically, reducing a pair to multiplicity t+δ with a disjoint witness of size at most t sets B=min(U,h+δ,t+δ), leaving at most max(0,t−h) extra. The clipped term still requires a P contact when it exceeds c+δ. The upper T₂ or T_M of span270 uses the same trim.

## Separate length cutoffs for two and three positions

Let m=M−1. The candidate pairs are precisely the geometrically possible pairs in the array poss. No positive multiplicity is required for a candidate. First treat the case that no candidate lattice of size two or three meets every member of size at most m. Both these sizes are then trimmed to m+δ, and the general two-charge ceiling R=floor(T₂/2) suffices as the allowance for rows of size at most m.

Otherwise let a be the greatest j in [4,m] for which some candidate lattice of size two meets every member of size at most j. Put a=3 if there is no such j. If a<m, all lattices of size two have a disjoint witness of size at most a+1. Trim both charges accordingly. Some candidate lattice of size three meets all members of size at most m in this case.

Write R₂ for the two-charge estimate restricted to a candidate lattice of size two, capped at R. Use R₃ for the analogous estimate with size three. They are needed only when a≥4 and a<m respectively. A row of length L contributes at least

    min(M−2,L−2) = (M−2)−Σ_{j=4}^{m} [L≤j]

charges, so

    N ≤ min(R, floor((T_M+(a−3)R₂+(m−a)R₃)/(M−2))).

Here R₂ bounds the measured rows of size at most j for every j≤a, by using the same size-two lattice. Likewise R₃ works for a<j≤m. The first case above uses (M−4)R in place of the two extra terms. The code tries a in descending order so the trims for size two can persist as a decreases. It restores the untrimmed tables before the separate case with neither covering lattice. At a cutoff contributing zero no upper bound for that empty interval of j is needed.

## Two specified positions

For J equal to the board, n≤36, the exact function tests all distinct roots u,v. For a pair whose P misses both, discard any root lying strictly inside the pair but in no eligible triple or quadruple trace. This leaves c′ usable roots. If c′=0 there is no charge. Otherwise the price is at most min(B,c′+[Q′ meets {u,v}]), by disjointness off P after at most one deletion and off Q′ without deletions. When P meets either root allow B plus the possible extra at P. Take the largest z basic prices after making these reductions.

Let H(u,w) be the sum of the extra fees U−B at pairs whose lattices contain u,w. The extra paid at lattices meeting {u,v} is bounded by their total extra and by C_h(u)+C_h(v). There is a further split.

* If a member of size at most h avoids both u,v, every contributing lattice meets this member. Pay the h largest sums H(u,w)+H(v,w) over w outside {u,v}.
* Otherwise every short witness omitting u contains v, and conversely. Pay H(u,v) once for the lattices containing both roots. For the other lattices at u, a witness omitting u has at most h−1 usable positions outside the pair. Use the h−1 largest H(u,w) there. Add the reflected estimate at v.

Take the worse of the two cases and the minimum with the earlier extra estimates. This proves the two-position cap. Its use in [span282.cpp](span282.cpp) has only the first two upper estimates on the extra, and applies on all full boards in its stated range. The basic simultaneous improvement and the length-cutoff argument above also hold in [span278.cpp](span278.cpp), which uses only the unrestricted choice of two positions for the extra through bound. Each version is a complete standalone estimate.

## Projection variant

Apply the two-position and repeated-residue arguments to windows of size four inside J as in the end of span270. For each pair, apply the increasing function

    F(c)=c+min(c,triple allowance)

to the local cap and all its conditional clips. The triple allowance includes the o restriction when P does not reach the exterior. For example the midpoint residue fee on Q′ is F(min(U,h+δ))−F(min(U,h)). For the individual root pair when P misses both, cap the basic charge at F(c′+[Q′ meets {u,v}]) when c′>0, and at zero when c′=0. The exact through test with one position outside J need only scan pairs of which at least one endpoint is exterior. The projection version in [span285.cpp](span285.cpp) always uses h=k=4 in the stated applications, hence no optional smaller witness hypothesis is needed. The exact pair refinement there is used for n≤36.

## Whole ranges and replay

Use the notation and subdivision in [range262.md](range262.md), including the hull bonus, the short-member accounting and the independent choice of either a direct estimate or an angular estimate with its own regular shortfall. The following commands extend the full J range through z≤floor(n²/13) for k=h=4 and 21≤n≤58. Values of M equal to 9,6,7 are tried independently. At o=0 the projection with a nonempty exterior is unused. The projection module remains an import of the script.

    sh make284.sh
    sh make264.sh
    sh make245.sh
    sh make262.sh
    python3 -IBu range284.py 21 58 0 13

The [range log](range284o0-13.log) reports 10936 rectangles and zero open board sizes. With 282 replacing 284 and divisor 14 instead of 13, the [earlier log](range282o0-14.log) reports 9598 rectangles and zero open board sizes.

For a direct consistency check against finite compatibility cliques, additionally build the projection variant and run

    sh make285.sh
    python3 -IBu audit284.py 2500

The [audit log](audit284.log) tests all 15819 crooked subsets of [14] of size at least four for the window enumeration and shared-progression classification. On 5141 seeded examples on [8] through [13] with actual short witnesses and ordinary intervals the check compares exact clique optima with the unrestricted, through-two, crooked-projection and rooted projection bounds. The examples include 201718 candidate rows. This is a check on the implementation in addition to the counting proofs.
