# Joint tests for several disjoint triples

Use the [disjoint-triple computation](../port52/README.md). This version on boards through 40 uses the [step-two and step-three splits](../spark/README.md) and [exterior bounds](../coast/README.md). Subtract losses already charged at fixed steps from the remaining allowance. Each surviving nonordinary list on one of these steps is the suffix starting at the first present progression of the chosen residue. The other steps have no prescribed residue. The following are additional reductions.

## Conditioning on the first triple

A possible triple $Y$ outside the root pays at most its row bound from the disjoint-triple computation. A closer bound takes $F_Y(z)=\sum_{y\in Y}f(y,z)$ at every label $z$ outside $Y$ and $c$. Sum its three largest entries and divide by nine with rounding down. This uses the same other three columns for all rows. Keep a candidate only when each available bound on $U$ is sufficient for a counterexample, using the current upper bound on $R$, the upper allowance on $t$ and the mandatory progression omissions of this one four-member. Recompute the maxima of the direct and omission-adjusted bounds over the remaining candidates. Every actual triple of any counterexample must be in this list.

## Tests for each pair of triples

For disjoint $Y,Z$ on the list one needs both four-members $Y+c,Z+c$. Charge the joint progression omissions. For ordinary intervals, each four-member must be hit. An interval spanning $p$ misses a four-member precisely if its left endpoint is greater than the member's last term at or left of $p$ and its right endpoint is less than the first term at or right of $p$. The intersection of the two missed rectangles uses the larger of these last-left terms and the smaller of the first-right terms. Count their union among the possible ordinary cells. For nonordinary cells count the capacity loss when compatibility with both four-members is imposed. At steps two and three intersect the bit masks within each residue, restricting to the suffix if fixed, and use the largest compatible count over remaining residues. At larger steps initially charge the larger of the two individual losses summed over these steps, then add the balance up to the sum of the joint losses, computed by the same capacity rule. These are lower bounds on the total deficit $D$. The two classes of losses are disjoint.

For the price of $U$, fix any order on $Y$. For members whose first hit is a particular $y$, use any order of $Z$. This second order may depend on $y$, since the first-hit classes are disjoint. The same operation with $Y,Z$ exchanged is valid. The routine gridValue minimizes the sum in both directions over the six first orders, using the least second-order price for each row of that first order. It may stop early at any valid bound already below the required value.

For a further check on earlier exclusions in detailed, let $J$ be the actual set of positions preceding the two hits, excluding $c$. In the [marked-reserve calculation](../../../../../independent/lockcover.md), add $J$ to the list of positions which cannot be private. In particular also remove them from the possible private extra labels. Use the second marked bound with this list, taking $n$ as the entire board size and charging no other subtraction for exclusions in that bound. In the independent clipped bound from the [rooted calculation](../floor/README.md) use the reduced number $n-1-|J|$ of available positions and omit $J$ from the possible private extras. These omissions cannot discard an actual row of the class, since every such row avoids all positions in $J$. Take the smaller of these prices and the previous bound. The code tries six choices for the first order with two choices for each second order. Each gives a valid upper bound on $U$.

For $R$ use a size-$h$ member $H$ missing $c$. It contains a term of $Y$ and a term of $Z$. Try each of the nine possible pairs and use the sum of their first-hit scores adj plus the largest $h-2$ such scores at other labels distinct from $c$. Maximize over the pairs and divide by $h$ with rounding down. This conditional bound on $R$ is combined by minimum with its independent estimate.

## Required number of four-members

Let $L$ be the current upper bound on the number of four-members. Let $A,N$ denote the remaining progression allowances after charging the fixed steps, $d$ the joint loss just computed, $r$ the conditional bound on $R$, and $g$ the bound on $U$ for this pair of triples. For a counterexample one needs
$$t\ge B+1-A-N+d-r-g.$$
This right hand side is req. The expression in the code cancels $L$ from the earlier need value. If req exceeds $L$, the pair is impossible. If it is at most two, or if more than 128 edges would survive, the code conservatively retains the previous allowance for further recursion.

Otherwise construct a graph on the listed triples with the surviving pairs as edges carrying their req values. For each $3\le t\le L$, keep only edges of value at most $t$. A counterexample with $t$ four-members supplies a clique of size $t$. There must be at least $\binom t2$ edges. Some edge must have at least $t-2$ common neighbors whose triples together use at least $3(t-2)$ labels, since all actual triples are disjoint. Discard the node if no $t$ can pass. This argument only tests necessary clique conditions.

## Replay

The SHA1 of stairs.cpp is 55223657429d1b9975776cf8b597ffb0027ed40c. The complete parameter split runs all four choices of the third component below.

    bash build.sh
    python3 -IBu check.py 24:5:0:4
    python3 -IBu probe.py 25:5:0:12

The [unified ledger](../largeledger.py) gives the source of each covered pivot with --csv. An OPEN or a node cutoff does not count as a proof.
