# Extra regular deficit from the third terms of triples

This gives an additional uniform reduction in the setting of [range262.md](range262.md). The two largest minimum avoiding lengths are both four, J is the full board, and p lies in the hull of every member. Let z count pairs contained in no ordinary member. Then the bound binom(n,2)+ceil(n/4) holds for **every 21≤n≤58 with z≤floor(n²/11)**. This covers every possible e and every arm imbalance. It is a sufficient geometric condition only.

The charge proof is in [span258.md](span258.md), [span270.md](span270.md), [span284.md](span284.md) and [span288.md](span288.md). Here are the additional reductions for small n. As in those notes the measured crooked rows have size at least four.

## Accounting for the two roots

Fix distinct a,b contained in every member of size less than four. Let Z be the third positions of all actual triples, so t=|Z|. The unrestricted estimate covers the case with no pair and t≤1 by reserving one. The following estimates need only cover the case of an actual pair or t≥2. Denote by V the number of measured crooked rows containing a or b, and by U the number of other measured crooked rows.

If the pair {a,b} is present, every member hits it. Otherwise t≥2 and every member avoiding a,b contains all of Z. The number U plus the number of short members (size less than four) is at most n−1, as in span258. If t≤n−3 this improves to n−2. Indeed the pair case costs t+1, the case U≤1 without a pair costs t+U, and in the remaining case the [fixed-pair theorem](../pairs/fixed-pair.md) on the board without a,b gives U≤n−2−t. The ordinary count already includes its actual length-three members, so using all short members in this reserve is conservative.

Let l,r be the numbers of allowed left and right cell indices starting at zero in the certified central covered square of side Q that give a cell avoiding both roots. Equivalently l starts at Q and is reduced to the distance to the nearer root on the left, counting a root equal to p as on both sides. Define r by reflection. This leaves an l by r rectangle of covered cells avoiding both roots. At least lr−e of them occur. If lr>e+1 there are two distinct actual ordinary members missing both roots. Consequently the pair is absent and t cannot be n−2, since that would permit only the single member consisting of all nonroots. Use the n−2 reserve in this case.

## Center and hull conditions on the extra fees

Use the exact two-root extra-fee split from span284. In either case one pays a sum of nonnegative point prices f on at most k positions of a short witness. When a specified position, called the guard, has already been used it is removed from the list of priced positions. The remaining k equals h−1 in this case, and equals h without a guard.

A witness must have at least one position on either side of p, including p on both sides, because p belongs to its hull. Also, for 1≤i,j≤Q with ij>e it must have some position in [p−i+1,p+j−1]. There is an actual ordinary interval there, by the covered square. For each of these ranges not already meeting the guard, cap the last of the k largest prices by the highest price in the range. Indeed the other k−1 positions cost at most the largest k−1 prices. Take the minimum over these individual restrictions. This is allowed in [span295.cpp](span295.cpp). Testing only j=floor(e/i)+1 for each i suffices as a valid test. [span292.cpp](span292.cpp) uses this and the preceding one-unit reserve adjustment without the next refinement.

## Diameter and regular losses

Suppose lr>e. Then at least one actual ordinary interval in this rectangle misses both roots. Thus the pair is absent, t≥2 and all such ordinary intervals contain Z. Define i,j by the left and right extents from p of the hull of Z together with p. Necessarily 0≤i<l and 0≤j<r, with i+j>0, and

    lr−(l−i)(r−j)≤e.

Indeed the (l−i)(r−j) cells are the only ones in this rectangle containing Z. Let D be the greatest i+j passing these tests. If there is no such choice this root pair is impossible, so using zero for D in that branch is harmless.

In the extra-fee branch with a short witness avoiding both roots, the witness contains at least two points in [p−i,p+j]. Pay the two largest prices there and the h−2 largest prices overall, maximizing over eligible extents. This is an additional cap for the first branch only.

Every regular member of step d>D must meet a or b. Otherwise it contains two distinct points of Z at distance at most D. For each d≥2 let H_d be the number of candidate progressions of length at least four spanning p in the most numerous residue, the allowance used in the hull bonus of range262. Let C_d(x) count such progressions containing x, over every residue. Reclaim the additional regular loss

    Σ_{d>D, d≥2} max(0,H_d−C_d(a)−C_d(b)).

When lr≤e set D=n, so there is no extra loss. Since J is the full board, p=A−1 on the zero-based board. Thus the earlier hull bonus uses exactly these H_d, and the extra loss is disjoint from it.

The exact two-charge total for each pair is reduced by twice this additional loss and twice the improvement to the short reserve. Divide by two after maximizing over the pairs. The second output of span295 is therefore a ceiling for V **after** the root-dependent credits, for the branch of the proof needing an n−1 reserve. Equivalently it bounds V+U+short count minus the additional regular loss and minus n−1. The unrestricted first output retains its old meaning. The second output can be minimized with any uncredited bound for V since both additional credits are nonnegative. In particular it can be used in the ordinary branch test against B+bonus−n+1 and as justification for an unrestricted angular calculation with reserve one in the remaining case. The second output should not be used as a bound on V alone.

## Replay and coverage

The first calculation uses the root-aware refinement just proved. The second uses the earlier span284 estimate. Both have the additional nested option from the end of span288 at M=12 and the angular option of range262. The scripts use upper z,e in the counts and lower z,e in the budget, as before.

    sh make245.sh
    sh make262.sh
    sh make264.sh
    sh make284.sh
    sh make290.sh
    sh make295.sh
    python3 -IBu range295.py 21 25 0 11
    python3 -IBu range290.py 26 58 0 11

The [small-board log](range295o0-11.log) has 1775 rectangles and all five PASS lines. The [larger-board log](range290o0-11.log) contains all 33 PASS lines from 26 through 58, totaling 29953 rectangles. It was run from 21 and reports four earlier misses, all in the range covered independently by the small-board log. The two disjoint ranges in the replay above account for 31728 rectangles.

For a shorter calculation at z≤floor(n²/16), only the following build and command are needed. They use neither the angular fallback nor the extra regular loss from Z.

    sh make292.sh
    python3 -IBu direct292.py 21 58 0 16

The [direct log](direct292o0-16.log) reports 7408 rectangles and no misses for 21 through 58. This alternative needs only the multiple-charge and short-member lemmas, the hull allowance and the first two sections of this note.

For a consistency check on the nested bound independent of the regular accounting, run the following with the projection comparison module.

    sh make285.sh
    python3 -IBu audit290.py 350

Its [log](audit290.log) has 746 charts containing 28997 candidate rows. The [corresponding check](audit288.log) of span288 used 1500 trials per board, yielding 3087 charts and 120433 candidate rows. These supplementary tests check the implementation. The counting arguments and rectangle verification prove the case exclusions.

## Short direct replays

The following intermediate versions provide two standalone checks with few dependencies. [direct295.py](direct295.py) applies only the root refinements on this page and the multi-charge estimate of span284 at M=9,6,7. [direct296.py](direct296.py) also permits the nested estimate of span290 at an individual unsuccessful cell. These direct runs need no angular estimates or projection estimates.

    sh make295.sh
    python3 -IBu direct295.py 21 58 0 15
    sh make290.sh
    python3 -IBu direct296.py 21 58 0 14

The [divisor-15 log](direct295o0-15.log) has 8312 successful rectangles. The [divisor-14 log](direct296o0-14.log) has 10040, with no open board sizes in either case. All these checks assume k=h=4 and J equal to the board.

The log consistency tool [check_span.py](check_span.py) reads the disjoint ranges in the stored summaries, checks every index, threshold, PASS line and rectangle total and reports [these totals](check_span.log). It verifies the recorded coverage. Recomputing the inequalities uses the replay commands themselves.
