# Rooted crooked members with just one unspanned pair

Fix c in a board of n consecutive integers and use N=n−1. A member is crooked when it is not an arithmetic progression. An unspanned pair of X through c means two points of X other than c for which no arithmetic progression contained in X contains those points and c. The question assumes every two different members have a nonempty arithmetic progression as intersection. Thus any unspanned pair of X is private among all members through c.

## Classification

Translate c to zero. A crooked X with at least four terms has exactly one unspanned pair only in the following three forms, with a signed nonzero integer d.

    d · {0,1,2,−2}
    d · {0,1,2,4}
    d · {0,1,2,3,4,6}

Indeed choose any nearest nonzero term d, allowing a tie. A progression in X through zero and d must have step |d|. Its step divides |d|, and a smaller step would put a point of X strictly nearer to zero. Let P be the maximal consecutive segment at this step in X containing zero. Each y outside P gives an unspanned pair with d. As X is crooked there is at least one such y. If there is just one unspanned pair then there is exactly one such y, and −d cannot be present, since it would also form an unspanned pair with y. This handles a possible tie without assuming uniqueness in advance.

Thus P consists of 0,d,…,md for some m≥2. Pairing y with 2d must give a progression through zero in X. Its step divides 2|d| and is at least |d|. Step |d| is impossible because y lies outside P. The step is therefore 2|d|, so in particular y is on the d-grid. It is the only possible new term of that progression outside P and hence must be either −2d or the first even multiple beyond md. In the latter case m is even and y=(m+2)d, since y=(m+1)d would extend P.

If y=−2d and m≥3, a progression spanning y and 3d with zero has step dividing |d|, impossible. Thus m=2. In the other case let v=m+2. Every i in [2,v−2] must have gcd(i,v)>1, or again the necessary step would divide |d|. Among the even integers v≥4 this leaves only 4 and 6. For v=2r≥8 use i=r−1 when r is even, or i=r−2 when r is odd. Both lie in the specified range and are coprime to v. This proves the list. Directly in each displayed set the only unspanned pair is d,y.

Write L and T for the numbers of available board positions to the left and right of c. The first form permits at most 2 floor(min(L,T)/2) signed values of d. At any fixed signed d the second and third forms cannot coexist since the shorter is a crooked subset of the longer. Together they permit at most floor(L/4)+floor(T/4) rows. Thus all three types together number at most

    e(N) = floor(N/2)+floor(N/4).

## Consequences

Write R for the number of rooted crooked members, K₃ for the number of crooked triples through c, and A₀ for the number of rooted progressions of length at least three. By the [rooted regular allocation](../pairs/common/rooted.md), at least A₀−floor(N/4) pairs are protected by actual rooted progressions. No protected pair can be used by a crooked member as unspanned. Every crooked member has an unspanned pair, and all but the K₃ triples and the listed exceptional members have at least two. Hence

    2R + A₀ ≤ binom(N,2) + floor(N/4) + K₃ + e(N).           (1)

In a counterexample with no singleton and at most one pair put U for the number of crooked members missing c and A₁ for the number of progressions of length at least three missing c. These reductions hold for n≥52 by [few-crooked.md](../pairs/few-crooked.md). Since R+U+A₀+A₁ must be at least binom(n,2)+ceil(n/4), subtraction gives

    R ≤ U + A₁ + K₃ + e(N) − n.                            (2)

In the notation of [cases.md](cases.md), R=R₀−C. With an upper bound H on U, (2) therefore gives C≥R₀+n−H−A₁−K₃−e(N). If all avoiding members have size at least h, use A₁≤sum_d f(h,1+floor(N/d)), over 1≤d≤floor(N/(h−1)), where f is the intersecting interval maximum from [regular-avoiders.md](../pairs/common/regular-avoiders.md). At step one omit this summand if every ordinary member contains c. Otherwise the step-one term can be reduced to f(h,w) at upper width w of the ordinary union.

When k≥4 all triples contain a second fixed position, so K₃≤n−2 by the [fixed-pair theorem](../pairs/common/fixed-pair.md). A stronger bound may be available in an individual case, such as no triples or just one. If the triples through c are disjoint off c, take K₃≤floor(N/2).

## Four-cycles among triples

Form the simple graph on the N other positions with an edge xy for each triple {c,x,y}. Every member missing c is a vertex cover. Suppose at most M crooked members missing c can contain a given pair. A four-cycle forces every cover to contain one of its two pairs of opposite vertices. It would imply U≤2M. Thus whenever U>2M the graph has no four-cycle.

For example, with minimum avoiding size h≥11, [chainpair.py](chainpair.py) as justified in [small119.md](small119.md) gives the choice

    M = n−3 + min(0,direct(n,1,h,height=6)[1]).

Use a single ordered partner at cost one, with c already excluded. The number of available positions n−1 is at least h here. The fixed-pair theorem alone gives the alternative M=n−3.

In a graph without a four-cycle, any two vertices have at most one common neighbor. With E edges and degrees d(v), sum_v binom(d(v),2) ≤ binom(N,2). By Cauchy this implies

    K₃ ≤ E ≤ floor((N+sqrt(N²(4N−3)))/4).

Also let B be any cover of size h. Each vertex v has d_B(v) neighbors in B. Then E≤sum_v d_B(v), while sum_v binom(d_B(v),2)≤binom(h,2). In particular E≤N+binom(h,2). Each is an independent upper bound whenever U>2M.

## Three charges

Suppose now that |X|≥5 and X has at most two unspanned pairs. Assign such rows injectively to slots of the following types, in coordinates about c and for a suitable signed nonzero d. Except for one case specified below, the slot will itself be an unspanned pair of the row.

    (d,−2d), (d,−3d), (d,4d), (d,6d).

To see this choose a nearest d as before and write all coordinates temporarily in units of this signed d. Terms off the grid may at first have nonintegral coordinates. Write P=[−a,b] for the maximal consecutive integer segment through zero, with b≥1. Each of the one or two points outside P gives an unspanned pair with 1, and also with −1 if a≥1.

Suppose first there is just one outside term y. If a≥1 then both allowed unspanned pairs have been used. At least one of 2,−2 belongs to P, and it spans with y. A step through zero and that term is at least one and divides two in the sense of integer multiples. Hence it is one or two. Step one cannot reach y. Thus y is even. Reflect if necessary so y is positive. It is the next even integer beyond b and cannot be b+1, so y=b+2. If a=0, then b≥3. At least one of 2,3 spans with y, by the allowance of two unspanned pairs. A progression through zero and 2 can use only step two if it reaches y. One through zero and 3 can instead use step three or step 3/2. These are all possibilities since the step is at least one and the number of gaps between zero and the chosen term is integral.

Step 3/2 requires the term 3/2 in X, so y=3/2. In original coordinates write d=2g. The pair 2g,3g is unspanned since any step divides g in absolute value, below the nearest nonzero distance. Assign this row to the slot (g,6g). There is at most one such row per signed g by privacy. Every other assignment below to (g,6g) has both 2g and 3g in its member. Therefore no such assignment can collide with this case.

In the other possibilities y is either −2, −3, or the first multiple of the chosen step beyond b. In the negative cases use the listed pair with 1 immediately.

In the positive cases y is an integer, y−b is 2 or 3, and at most one integer i in [2,b] can be coprime to y. Otherwise a progression witnessing spannedness would have to use step one and fill the missing next position. More explicitly both y and i are on the integer grid and there is no other exterior term, so every such progression through zero is on the integer grid as well. If y is even and at least eight, the two complementary coprime residues used above, r−1 and r+1 when r=y/2 is even, or r−2 and r+2 when r is odd, both lie in [2,y−3]. This gives a contradiction. If y is odd it must have arisen from the prime 3 and is at least nine, so 2,4 are two such residues. Thus y is 4 or 6. Use the slot given by 1 and y in these units. When y=6 one has b≥3, so both 2 and 3 lie in the row.

If there are two outside terms then a=0, b≥2. Both terms span with 2. As before the step must be two for each of these witnesses. Thus they are even integers, with the first extension on each occupied side present. If either is negative then −2 is present, giving the desired pair. Otherwise the first new term is v=b+2, with b even. All i in [2,b] span with v. As above this forces v to be 4 or 6. Use the slot given by 1 and the nearer v, which in the case v=6 has b=4. This proves the stated noncollision for the fractional case as well.

The number of slots is at most

    b(N)=floor(N/2)+floor(N/3)+floor(N/4)+floor(N/6)

since the larger absolute offset determines the smaller one for each type. Hence there are at most b(N) such rows. Let K₄ count the crooked members of size four through c. Comparing each crooked member with three charges, the triples miss at most two each, the four-term members and these exceptional larger members at most one each, and any additional one-unit loss occurs only in the classification of one unspanned pair. Hence

    3R + A₀ ≤ binom(N,2)+floor(N/4)+2K₃+K₄+b(N)+e(N).

In a counterexample as above this gives

    2R ≤ U + A₁ + 2K₃ + K₄ + b(N) + e(N) − n.              (3)

When k≥5, K₃+K₄≤n−2 by the fixed-pair theorem. In the k=4 alternative where any two 4-members meet in one or three points, use K₄≤n by [rods.md](../algebra/rods.md).
