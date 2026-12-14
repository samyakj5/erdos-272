# Removing occupied positions from both private-label counts

This strengthens the two-anchor estimate in [Keystone](keystone.md). It applies to crooked rows of minimum size $k\ge 4$ through $x<y$, with $i$ specified other positions forbidden. The auxiliary Lean file [MarkedReserve](../kernel/Conjectures/Erdos272/MarkedReserve.lean) proves the two-resource counting step and the rule for occupied progressions. The identification of the sets in that inequality and the finite evaluation here are separate mathematical arguments.

## Two uses of a private label

Write $g=y-x$. For each row $X$, let $A_X$ be the union of its subprogressions through the two anchors. Every $v\in X\setminus A_X$ is private. It occurs in no other row in this group. Let $G$ consist of the rows with $A_X$ crooked. Outside $G$ there is at least one private label. When there is just one, $X=P+\{v\}$ has a progression $P$ of length at least $k-1$ through both anchors. Let $W$ contain all possible such labels, using the interval exclusions of Keystone. The enumeration may leave in labels which are actually spanned.

Let $O$ be any set of non-anchor positions that cannot be private labels. With $V$ the board less the anchors and any prohibited positions, one has
$$2N\le |V\setminus O|+|W\setminus O|+2|G|.$$
Indeed each row outside $G$ uses two private labels or uses one that is also in $W$, and the two resources have separate capacities. This is the Lean lemma marked_budget. In particular occupying a label in $W$ can decrease both counts.

## Pricing the exceptional rows

Use order ideals $D$ as in Keystone, and write $d(D)$ and $p_h$ as there. Include the following positions $M$ in $O$.

* All internal positions of reduced denominator in $D$ along $[x,y]$.
* For each $h\in D\cup\{1\}$ with $p_h>0$, and each side of the board accommodating that step, the nearest exterior point at distance $g/h$ from the nearer anchor, provided the corresponding group of exceptional rows is nonempty.

All are occupied in the actual family. The allowance for $2|G|$ is $2d(D)$ plus $2p_h$ for each nonempty group. For maximizing the estimate one can include every possible group even if it might be empty. Enabling one such allowance increases the last term by at least two, and removes at most one label from each of the two resources. The C++ function plan enumerates these possibilities as a bit mask and the gross allowance. Its dividend tests use $g\le 59$. There are fewer than 64 ideals per such gap, and all masks fit 64-bit unsigned integers.

If there is no row outside $G$ with just one private label, replace $W$ by the empty set. Otherwise, the progression of one such row contains a subprogression $Q$ with the same step $d\mid g$, length $\max(k-1,1+g/d)$, containing both anchors. All its non-anchor positions are occupied. At least the private label of that row lies in $W\setminus Q$. Enumerating all possible $Q$ is simultaneous over the entire group, so no multiplicity factor is needed.

The function hullmark takes $O=M\cup (Q\setminus\{x,y\})$ in the case where $Q$ is required, and $O=M$ otherwise. All genuinely used positions there lie in actual rows and hence are distinct from the $i$ exclusions. In enabling fictitious groups we charge the extra two units as above, so the result is an upper bound even if the fictitious point is excluded. Subtract $i$ in the numerator of this estimate.

## Positions already spanned by ordinary intervals

The second evaluation mandatory starts with the same occupied sets. Add the third position in every three-term progression through $x,y$. Also add non-anchor positions in the union of ordinary members containing both. Any row with such a position has an intersection progression spanning it together with $x,y$.

Use the notation of [Masonry](masonry.md). If $L\le x<y\le R$ and $y\le p$, the ordinary member with left endpoint $L$ covers $[L,p]$. When $x\ge p$ use $[p,R]$. For $\ell=\min(p,x)-L+1$, $r=R-\max(p,y)+1$, if $\ell r>z$, at least one actual ordinary member contains both anchors. All such members contain $p$. Their union extends to the left at least as far as $L+\lfloor z/r\rfloor$ and to the right at least as far as $R-\lfloor z/\ell\rfloor$ by the costs of the definitely uncovered strips. Add their guaranteed common coverage to the occupied set. An anchor has already been removed, so it is never charged here. These extra positions can coincide with the $i$ prohibited ones. Accordingly this second evaluation does **not** subtract $i$. The two bounds are combined by taking the minimum.

The implementations are [lockhull.cpp](lockhull.cpp) for the first estimate and [lockcover.cpp](lockcover.cpp) for both. The earlier bounds on the number of rows remain available independently.
