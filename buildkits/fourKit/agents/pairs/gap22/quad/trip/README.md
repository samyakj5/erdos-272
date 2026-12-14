# Using a third four-member and three anchors

This checks complete pivots left by [the two-witness test](../pulse/README.md). Use stairs.cpp with SHA1 37a8e791b21a79908f62fc24e20b92cb24f15090. All assumptions and preexisting bounds are unchanged. Only a final test in a surviving step-three case is added.

Suppose the four-members $Y=\{c,x,y,z\}$ and $Z=\{c,x,a,b\}$ have the stated intersection $\{c,x\}$. There is a third four-member $T$ missing $x$ and containing $c$. Try every eligible choice of $Y,Z,T$ among the viable four-members and require the actual intersections to be progressions. The common deficit $D$ is at least the largest of the three separate debts. The required lower bound on $U-D$ is goal minus the adjusted ordinary allowance minus the current bound on $R$, plus one. The adjusted allowance already includes the deductions in the step-two and step-three splits.

For avoiders through $x$, try all six first-hit orders on the three positions of $T$ other than $c$ and take the cheapest bound, also keeping degree at $x$. For those missing $x$ and $c$, try both orders independently in $\{y,z\}$ and $\{a,b\}$. Thus for one order choice there are four first-hit classes with anchors $s,t$ and forbidden set $J$ containing $c,x$ and the earlier partners. Take the existing pair price $V_{|J|-1}(s,t)$. If $s,t$ are both outside $T$, one may additionally split on the first hit of $T\setminus J$. Process these positions in increasing order and append each to $J$ after its own class is charged.

For a third hit $u$, use the arithmetic-progression hull $H$ of $s,t,u$, with step the gcd of their differences. If at least two rows in this class occur then each row contains all of $H$ by progression intersection with another row. The class therefore has at most one row if $H$ hits $J$. Likewise, if $H$ contains three labels of $Y$, $Z$ or $T$ forming a crooked triple, there is at most one row. Indeed the fourth label in that witness is $c$ and is forbidden, so the intersection would be that crooked triple. Otherwise the minimum size of a crooked row in a class of at least two is $K=\max(h,|H|+1)$. Use the minimum-size theorem on $n-|J|$ available positions and any pair of anchors in $H$, including the applicable correction. Also apply the existing pair prices at $|J|-1$ exclusions to every pair in $H$. Raise the resulting cap to at least one to allow a single row with no hull condition. Sum the third-hit prices and retain the cheaper of that and the original pair cap.

The cheapest of the four grid orders bounds all rows in the second group. Combine with the first group and subtract the largest proposed debt. A combination is impossible if this falls short of the required bound. Early returns in trim simply use the cheaper-order bounds before third-hit improvement or skip a combination already too small. The node clears only when every possible choice of witnesses has been excluded. If the test fails, the ordinary staircase can still split.

## Replay

    bash build.sh
    python3 -IB probe.py --scan /path/to/pulse-logs
    python3 -IB probe.py 22:5:1:8 22:5:1:9

The scanner prints n:h:c:p for every failed pivot. Use its output as arguments to probe.py, which reports FIXED only for a complete proof of that pivot. For the historical split runs, option --skip-local omits five pivots already covered locally in [test.log](test.log) and [e3.log](e3.log). Their log fields are n, h, c, p, the checker result (1 for success), the number of nodes, the unused diagnostic buffer and elapsed seconds. The single-pivot runner in test.py uses a lower hard cap of 200,000 nodes and otherwise the identical counting algorithm. A cap returns zero and cannot establish a success.
