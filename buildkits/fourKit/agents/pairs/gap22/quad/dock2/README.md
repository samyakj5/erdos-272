# Grouped split for disjoint four-member petals

Use [the disjoint petals check](../tiller/README.md). This version still removes all four-members from the counts of crooked and regular members. The ordinary and nonordinary progression allowances begin at length five. Where the row avoids the center $c$ the threshold is $h$.

Group first-present choices for steps two and three as in [the grouped split](../jetty4/README.md). This checker has no later-step toll from the groups. A position pair is therefore guaranteed ordinary coverage whenever the current panel has more than budget cells covering it. A proposed member has to intersect some progression of each block in a nonempty progression. In the two-witness scan, if no index in the block is compatible with both witnesses, the cost exceeds budget and that pair is discarded. Full single-index alternatives are included whenever needed.

Apply [registration](../registration.md) only to the classes of crooked members of size at least five through $c$. Each possible ordinary interval of the panel through $c$ of length at least five, without guaranteed endpoint co-coverage, registers its two endpoints along with $c$, moving either endpoint inward by one if it equals $c$. The enlarged occupied masks are used for each first-hit price in the size-$h$ witness $H$ missing $c$. All intervals charged to deleted rows meet $H$ and contain $c$. They therefore intersect every four-member, including the two witnesses $Y+c,Z+c$. One may still subtract all missing intervals disjoint from one of the witnesses and the full nonordinary losses.

The function registration revises adj by the new prices at each possible hit. Its largest $h$ values, summed and divided by $h$, give a bound on the surviving rooted count. This gives cut, a stronger required bound on the avoiding count before subtracting the expenses of $Y+c$ and $Z+c$. It is used to filter possible pairs. The ordinary and nonordinary deficit itself still uses the old raw bound, as in the original check. For a hit in $Y$ or $Z$, starPay adds the occupied positions of the corresponding witness to the registered mask. The choice of one hit in each petal used by conditional does not require those to be the only hits in those petals. The remaining graph and exact-$H$ arguments are unchanged.

The SHA1 of stairs.cpp is a1375987ba53d67e51219a1e5045cae6a45f3447. For example, one can run the following commands.

    bash build.sh
    python3 -IBu check.py 26:5:2:4
    python3 -IBu probe.py 25:5:4:12

The [ledger](../largeledger.py) reads accepted full shards and successful single-pivot receipts.
