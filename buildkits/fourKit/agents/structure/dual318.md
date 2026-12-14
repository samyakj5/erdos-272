# Primitive coordinates in the two-position estimate

Use the hypotheses of [dual314](dual314.md) with L≥4 and **all** additional positions good, so each H_v has at least two terms in [a,b]⊆I. The refinement below is used only if this holds. The ordinary estimate of dual314 remains available separately. The code in [wing318.cpp](wing318.cpp) and [wing319.cpp](wing319.cpp) is in `savings`, `middle`, `dual`.

For every row X with zero or one unspanned position take any additional spanned v. There is one since the row has at least four terms. The trace X∩I has step s dividing d_v, so s divides g. Each spanned additional position z satisfies s dividing d_z by the same argument. Call X incomplete if no progression in X contains both anchors and the whole trace. For an incomplete row s is a proper divisor of d_v. Otherwise H_v joins the trace. In addition, **every** position z in the trace with gcd(g,|z−x|)=s must be unspanned. Indeed spanning such a z would put H_z in X, and again join the trace.

For each v let f_v,l_v be the first and last positions of H_v in [a,b], and consider each proper divisor s of d_v. The s-spaced subdivision of [f_v,l_v] must lie in any such trace. Count the positions z of the subdivision with gcd(g,|z−x|)=s. Retain (v,s) if the count is zero or one. For all retained pairs at a fixed s, the code requires

    max_v f_v + s ≤ min_v l_v.

If this fails the refinement is skipped. All the endpoints agree with x modulo s. Hence two incomplete rows of this step would share consecutive s-spaced terms in their traces, making the common progression have step s and span both whole traces in their respective rows. There is at most one incomplete row per retained s. Let J count the retained s, and K the s admitting at least one retained v with zero primitive positions.

An incomplete fully spanned row must have multiple maximal rays in [x,y]. Indeed otherwise take its unique maximal ray, of step t. Every position lies in x+tℤ, since each spanning progression has trace with order dividing that of the maximal ray. If t=g, the spanned positions fill a single progression of step g, impossible. Otherwise x+t is a spanned additional position. Its hull meets [a,b] in two terms and forces s dividing t. Conversely all positions lying on the t-grid implies t divides s. Equality spans the whole trace, a contradiction. Thus the extra cost of incomplete fully spanned rows is at most

    min(K, #{d | g with ω(d)≥2}).

Here the second bound is the multiple-ray charge in [bridge305](bridge305.md). A one-unspanned row whose unique unspanned position lies in [a,b] is necessarily incomplete.

Every other fully spanned row has a unique maximal ray of step s on [x,y]. Indeed all its positions are on the s-grid, since s divides d_v for every v, and it has a progression spanning both anchors and the trace. Such a progression has step s by the trace condition. Extend the s-ray as far as possible. A position outside this maximal segment is strictly to the left of both x and a or strictly to the right of both y and b. As in bridge305 assign it an extending ray of step d>1 with d dividing g. For a left group at d to exist there must be some x−jd≥0 with j≥1 and x−jd<a. Equivalently x≥d and x mod d<a. A right group needs n−1−y≥d and (n−1−y) mod d<n−1−b. There are at most ω(d) rows in each such group.

Every nonempty group uses x−d on the left or y+d on the right. These positions are distinct across groups and cannot be an unspanned payment of any row. Therefore each saves one in the n−2 private-label bound. When such a first extension is outside [a,b], it saves another in the bound m on unique exterior payments. We may use the following nonnegative total for each eligible group, even if it is empty.

    Left    2ω(d)−1−[x−d<a]
    Right   2ω(d)−1−[y+d>b]

Let E be the sum of these charges. Then

    2N ≤ n−2 + m + E + J + min(K, #{d | g with ω(d)≥2}).

Indeed rows with at least two unspanned positions pay two private labels. Rows with exactly one pay that label and either an exterior charge or the incomplete-row charge. Fully spanned rows pay twice by the incomplete or group charges with the stated position credits. This proves the refinement.

To reproduce calculations, use the first-branch command of [dual314](dual314.md) replacing 314 by 318, and the two remaining branches together replacing 315 by 319. Earlier dependency files remain unchanged.
