# Charging omitted intervals to private labels

Suppose any two distinct members meet in a nonempty arithmetic progression. Fix a collection $\mathcal I$ of possible ordinary intervals, and let $D$ be the total deficit in the progression allowance. The number of intervals of $\mathcal I$ absent from the family is at most $D$. More tightly, write $D=D_0+D_1$ where $D_0$ counts exactly those missing intervals in $\mathcal I$ and $D_1$ is the other deficit. One can take $\mathcal I$ to be the entire current ordinary panel.

Partition a selection of crooked members into classes, and each class into slots. Each slot has two distinct anchors belonging to every member counted in it. The slot assignment must be unique for each member. First-hit partitions in any fixed orders suffice.

For each interval $I\in\mathcal I$ select **at most one** three-element set $P_I\subseteq I$. For every slot with anchors $a,b\in P_I$, add the third label of $P_I$ to that slot's occupied labels in the two-anchor bound. This requires no compatibility between the registrations for different intervals.

Call a triple unspanned in a member if the member contains the triple but no progression contained in the member contains the triple. An unspanned triple in a crooked member cannot occur in a second member, since their intersection would span it. In each slot delete temporarily the members with an unspanned triple consisting of the anchors and an added label. Each deleted member can be assigned to an interval $I$ registering one such triple. The interval is absent. No second deleted member can be assigned to the same interval, because it would contain the same triple. This injection works simultaneously across all the slots. For the surviving crooked members every added label, if present with the anchors, is spanned with them inside that member. Hence they satisfy the enlarged occupied masks in the two-anchor bound. The independent slot bounds without enlarged masks continue to hold on every subcollection.

Write $L$ for the sum of slot bounds using these enlarged masks. If each deleted member has been charged to a different absent interval in $\mathcal I' \subseteq\mathcal I$, if at least $d_0$ absent intervals in $\mathcal I$ lie outside $\mathcal I'$, and if $d_1\le D_1$, the count $C$ of the selected crooked members satisfies
$$C-D\le L-d_0-d_1.$$
All of the estimates hold for every ordering of the first-hit lists, so one can average or minimize over the orders independently in the classes. More precisely, one may optimize each class's enlarged bound independently and simultaneously realize the minimizing orders, since the injection only requires the registrations to be the same across classes. One may also take the minimum with any valid raw upper bound on that class before summing. The inequality controls a net count. A bound on the raw number of members or an upper bound on $D$ must instead use the original prices unless a separate argument applies.

## Four-member partial overlaps

Use [the partial-overlap notation](spur4/README.md). Split the crooked members into $R,X,G$ with anchors respectively

* $c$ and a hit of $H$,
* $x$ and a hit of $T-\{c\}$,
* one term of each petal $Y-\{c,x\}$ and $Z-\{c,x\}$.

Every pair of anchors touches both $Y$ and $Z$. Hence every interval charged by the injection meets $Y$ and $Z$. This allows $d_0$ to include the union of the ordinary intervals disjoint from $Y$ or $Z$. For the $R$ slots alone, every pair of anchors touches $Y,Z,T,H$. The ordinary intervals disjoint from any of these can all be used in $d_0$. Combining this variant for $R$ with raw bounds on $X,G$ gives a separate valid inequality. For either variant one can still use the full nonordinary compatibility loss in $d_1$. A nonempty but nonprogression intersection of an ordinary interval with a witness would require a different argument to be counted in $d_0$.

In the implementation, registration takes each eligible interval $[a,b]$ in the panel whose endpoints lack guaranteed ordinary co-coverage. If it contains $c$, register $c,a,b$, moving an endpoint inward by one when it equals $c$. If the interval misses $c$, take its endpoints and a third term between them, starting at the pivot clipped to the strict interior, increasing by one if it was exactly the midpoint. Each interval has length at least four, so these are always three distinct labels. The matrix paidBound applies the enlarged mask. The variables paidAdj, paidBox and paidDegree use orders averaged as for the original prices. A list of possible $H$ uses its conditional reduced price for $R-D$, decreased by the individual debt of $H$ or by a joint debt. Since the ordinary debt counts only disjoint intervals, this is covered by the $R$ variant above. The raw price remains available separately for deficit bounds.
