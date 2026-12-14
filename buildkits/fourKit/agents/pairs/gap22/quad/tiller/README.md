# Testing the missing member on the disjoint witness branch

This check strengthens the [joint disjoint-triple argument](../lock2/README.md). It inherits the entire setup, including the exclusion of every four-member from the classes of counted crooked members and regular members. The new tests concern the upper bound on $R$, the crooked members containing $c$ of size at least five.

## Occupied positions at the first hit

Take disjoint triples $Y,Z$ outside $c$ for which $Y+c,Z+c$ are actual four-members. A member $H$ of size $h$ missing $c$ has to contain some $u\in Y$ and $v\in Z$. For each order on $H$, count $R$ at the first hit of $H$. For a first hit $u\in Y$, every other position of $Y$ is occupied in the [marked-reserve](../../../../../independent/lockcover.md) calculation for the anchors $c,u$. Indeed, any counted row with such a position meets $Y+c$ in a progression containing that position and both anchors. The row cannot equal $Y+c$ since its size is at least five. Use $Z$ in the same way for a first hit in $Z$. The function starPay sums the smaller of this price and each older first-hit price over the $h$ possible ranks of $u$. Division by $h$ averages over the orders. In conditional apply it to the two labels $u,v$ and use the highest original scores on other labels. In pairGate apply it to every label of $H$ in either of the two triples.

## The three proposed rows

When the selected first members at steps two and three have been fixed (or those steps are absent), and the ordinary panel is fully decided, pairGate can enumerate $H$ by ranging over the $h$-subsets of the board. It skips this refinement at $n>33$ or $h>6$. Every actual $H$ must pass the pivot, unequal consecutive gaps, compulsory hits, omission of $c$, and progression-intersection tests with $Y+c$ and $Z+c$.

Let $d$ be the capacity loss of the three proposed rows together. For ordinary intervals, count the union of the three missed rectangles in the panel by inclusion-exclusion. Intersecting any rectangles uses the largest last position at or before the pivot, and the smallest first position at or after it. The step two and three losses use the fixed residue suffix and count all candidates incompatible with one or more of the three rows. For each larger step count compatible candidates in every residue, use the largest of those counts as an upper bound on members of that step, and subtract it from the original allowance. All losses are disjoint across steps. An early exit from a candidate for which the partial loss already suffices can only neglect a nonnegative further loss.

With $L$ the present upper bound on the number $t$ of four-members, $r$ the refined estimate for $R$ using $H$, $g$ the estimate for avoiding crooked members, and $A,N$ the progression allowances, a counterexample forces
$$t\ge B+1-A-N+d-r-g.$$
This is the expression cutoff minus the refined estimate, plus the loss $d$. Minimize over $H$, capping the result at $L+1$. If the minimum has already dropped to two, stopping the refinement is safe because two is already permitted and the code returns the old raw bound. The other early exit occurs when the running minimum has reached the previous lower bound, where no further improvement is possible. The remaining graph checks are unchanged.

## Replaying

    bash build.sh
    python3 -IBu probe.py 24:5:7:11

The SHA1 of stairs.cpp is 09de0ee64dd855def817e9d7939984f3375f3c5a. The [pivot ledger](../largeledger.py) identifies the successful log for each parameter.
