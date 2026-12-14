# The second minimum is four and a shorter member exists

The run in this directory covers precisely the following implication at each successful parameter. Let the board be the integers from 0 to $n-1$. A family of distinct nonempty subsets has a nonempty arithmetic progression as the intersection of any two different members. A singleton or pair counts as a progression. The minimum size of a member avoiding $v$ is defined for each $v$. The largest and second largest of these minima are $h>4$ and $4$. There is a member of size less than four and at most one pair member. Then the family has size at most
$$B=\binom n2+\left\lceil n/4\right\rceil.$$

The code uses one generic counting test. Its search variables are a root, a single common integer in the convex hulls, and a monotone staircase describing coverage by the ordinary intervals. It never branches on individual members. See [the fixed-pair bound](../../paircost/README.md), [the co-coverage bound](../../sea/four-cycle.md), [marked reserves](../../../../../independent/lockcover.md) and [one private pair](../../../../structure/onepair.md) for the shared counting lemmas. No stronger estimate on the number of very short members is assumed.

## Setup

Choose $c$ attaining $h$ and $u$ attaining four. Reflect to $0\le c\le (n-1)/2$. All members of size at most four contain $c$, and all shorter members contain $u$ too. Let $p$ be a common integer in the convex hulls, which exists because intervals on a line have the Helly property. Let $T$ count members of size below four, $R$ crooked members through $c$ of size at least four, and $U$ crooked members avoiding $c$. A crooked member is one that is not a progression. The remaining members are progressions of size at least four, ordinary at step one and nonordinary at higher steps.

A possible progression of size at least four must span $p$ and have size at least $h$ if it misses $c$. Each step uses a single residue since different residues are disjoint. Let $N$ be the sum over steps $d\ge2$ of the largest possible count among residues. The function nonordinary computes this directly. On the residue of $c$, orient the grid from $c$ towards $p$, and let $l,r$ be the available numbers of terms behind and ahead of $c$. Put $q=|p-c|$. On the full grid count intervals of length at least four spanning indices $l$ and $l+\lceil q/d\rceil$. On the forward grid of size $r$ count intervals of length at least $h$ spanning $\lfloor q/d\rfloor-1,\lceil q/d\rceil-1$. An out-of-range index gives zero. Other residues use the same floor and ceiling test at threshold $h$ without splitting at $c$.

## The staircase

Use the panel of all $[i,j]$ containing $p$. Call a panel cell covered if contained in an actual ordinary member of size at least four. Covered cells are monotone under restriction within this panel. Use column $s=n-1-j$ so the uncovered cells in each row have $0\le s<t_i$, with $t_i$ nonincreasing in $i$. The recursion keeps
$$\mathrm{Right}[i]\le t_i\le\mathrm{Left}[i].$$
Setting a cell $(i,s)$ covered decreases Left to at most $s$ for starts $\ge i$. Setting it uncovered raises Right to at least $s+1$ for starts $\le i$. These two cases are exhaustive. At each node $A$ counts eligible cells, size at least four and at least $h$ when avoiding $c$, except those known uncovered. Thus the ordinary count is at most $A$. The prefix arrays S and Q sum eligible and still possible cells containing prescribed indices.

For $x\le p$ put $r(x)=n-1-\mathrm{Left}[x]$ when $\mathrm{Left}[x]<n-p$ and $-1$ otherwise. For $y\ge p$ let $l(y)$ be the least $i$ with $r(i)\ge y$, using $n$ if none. Extend $r$ to the right by $r(p)$ and $l$ to the left by $l(p)$. For $x<y$ with $l(y)\le x$ and $y\le r(x)$, some ordinary member contains both. The union of such members contains $[l(y),r(x)]$. On this whole interval the trace of a crooked member through $x,y$ is a progression, since the two containing ordinary intervals can be glued along the overlap containing both anchors. The step is determined by the common trace between the anchors. In particular one can reject a proposed member having three consecutive terms $a<b<d$ of unequal gaps with $d\le r(a)$.

## Pricing a rooted class or two anchors

Use two kinds of classes. The first is $R$, with root $c$, size threshold $K=4$ and $m=n$ available positions. The other is part of $U$ through a specified root $x\ne c$, with $K=h$ and $m=n-1$, excluding $c$. For the number of rows through two specified anchors, excluding $j$ further distinct positions, use the following upper bounds, taking their minimum $V_j$.

* The [minimum-size theorem](../../paircost/README.md) gives $m-j-K+1+\eta$ with $\eta=0$ except possibly one unit at gaps $6,12,18$ for $K=4,5$, or $12$ for $K=6$. The unit requires both exterior board extensions by a full gap.
* If $x<y$ are co-covered, set $a=l(y),b=r(x)$. The [co-coverage estimate](../../sea/four-cycle.md) gives $n-1-b+a$ plus umbrella, minus one if $c$ is excluded and outside $[a,b]$. Ignore $j$ in this bound.
* For the two [marked-reserve bounds](../../../../../independent/lockcover.md) take $W$ from all viable singleton records described below. The first numerator for twice the count is $m-2-j+\mathrm{hullmark}$. The second is $n-2+\mathrm{mandatory}$. For the latter the initially occupied positions are $c$ if excluded, third positions of any three-term progression through the anchors, and $[a,b]$ when co-covered. Always remove the anchors from this mask. Do not subtract $j$ from this second numerator. The ideal calculation in plan is as in marked reserves. The two functions enumerate a progression containing the anchors of each possible step $d$ dividing their gap $g$ and length $\max(K-1,1+g/d)$, if a row with a single private label exists. The empty-mark alternative uses fee_tax in the first bound.
* The [clipped-cost argument](../../sea/high.md#pair-prices-for-the-avoiders) gives another numerator $m-j-K+2+\eta'_K(g)+|W|+L$. As there, use a longest progression **through both anchors** and compute $\eta'$ by maximizing coarse at $t=2$ over all divisor ideals. A row whose clipped cost is one consists of a progression $P$ through the anchors of size at least $K-1$ and one extra position $z$. Such a record costs one unit less than two. If no progression in the row contains the anchors and $z$, that $z$ is private in this class. Take $W$ to be the set of all viable such positions. Otherwise pay one for every viable ordered record $(P,z)$ of this kind, totaling $L$. Spanning is equivalent to containment of the smallest progression through the three positions, obtained by the gcd of their differences. The first-hit exclusions can be ignored when forming $W,L$.

There is a separate bound inside for a rooted class through $x$. In a crooked row, each pair $y,z$ not spanned along with $x$ is private, by progression intersection. Start with $\binom{m-1}2$ pairs and discard every pair co-covered with $x$ in a known ordinary interval. The remaining number is free. For computation, process each $y$ and discard all permitted $z>y$ up to $r(\min(x,y))$ if $x,y$ are co-covered. A row with only one unspanned pair has one of the [three shapes](../../../../structure/onepair.md) in coordinates from $x$,
$$d\{0,1,2,-2\},\quad d\{0,1,2,4\},\quad d\{0,1,2,3,4,6\}.$$
Try each signed $d$ respecting the board, $p$, ordinary coverage, minimum size and any exclusion of $c$. The second and third shapes at the same $d$ cannot both occur as the second is a crooked subset of the third. Let $E$ be this count. Then twice the rooted class size is at most free $+E$.

## First hits and alternatives for short members

If every row of a rooted class must hit some $q$ other positions, order them and charge the first hit, excluding earlier positions. With $j$ prior exclusions the resulting bound averaged over orders is
$$\frac1q\sum_{y\ \mathrm{partner}}\sum_{s=0}^{q-1}V_{j+s}(x,y).$$
For unknown partners take the largest $q$ partner scores. If a proposed partner is already excluded one may pad the list to size $q$ by arbitrary new distinct partners. All such prices are nonnegative on the stated ranges.

For $R$ take $q=h$ using a smallest member missing $c$. Also use the ordered-by-distance refinement $h(n-3)-\binom h2+1$ up to $n=36$, adding another one for larger boards as proved in [the fixed-pair note](../../paircost/README.md). For $U$ through $x$, when every short member contains $x$, there is a four-member missing $x$ since each point other than $c$ has minimum avoider size at most four. It consists of $c$ and three partners that must be hit. Use the averaged bound and the inside bound to give degree at $j=0$ or height at $j=1$. The latter is used for a previously omitted root. Tightening also maximizes over viable four-members missing $x$ at $j=0$. This is valid for both degree and height.

The code takes the maximum of these three upper bounds for $T+U$.

1. A pair $\{c,x\}$ occurs. Every avoiding member contains $x$, and every triple has form $\{c,x,y\}$. Count one plus the number of viable such triples plus degree at $x$.
2. No pair and at least two triples occur. All triples share $c,x$. If there are $t$ triples, each avoiding member omitting $x$ contains all $t$ distinct outer labels. Use $V_1(y,z)$ for any two of those labels, maximizing over viable choices and adding the number of viable triples. Independently the number of these avoiding crooked members plus $t$ is at most $n-1$. This is immediate if there is at most one. Otherwise each crooked member in this class has size at least $t+1$, since a row of just those $t$ terms would equal the intersection with another member. Use the fixed-pair theorem with $m=n-2$ available positions and $K=\max(h,t+1)$ allowing the extra one. Add degree at $x$.
3. There is just one triple $\{c,x,y\}$ and no pair. Every avoiding member hits $x,y$, giving the smaller of degree at either endpoint plus height at the other. Also consider a viable four-member $\{c,a,b,d\}$ missing both $x,y$. If one occurs, charge first hits in the two disjoint lists, averaging over both orders. For each of the six anchor pairs the average price is $(V_0+2V_1+2V_2+V_3)/6$. Maximize over such four-members. Otherwise, a four-member missing $x$ contains $y$, and conversely. Avoiders through both cost at most $V_0(x,y)$. Those through $x$ alone must hit one of the two other labels of the four-member missing $x$. Use the cheaper order with prices $V_1,V_2$, maximizing over viable witnesses. Do the same through $y$ alone. Take the larger of the two alternatives, and intersect this bound with the degree and height bound. Add one for the triple.

## Deficits and iteration

Put $D=(A-\#\mathrm{ordinary})+(N-\#\mathrm{nonordinary})$. A counterexample forces
$$D\le R+U+T+A+N-B-1.$$
Start with the bounds omitting the marked and clipped prices and all deficit tests. At any upper bound room on $D$, require proposed triples, four-members and singleton records to span $p$, to pass the unequal-gap test and to have debt at most room. Debt is the sum of two losses.

* Count still possible ordinary cells missing the proposal using Q and the nearest terms to either side of $p$. If the proposal contains $p$, the loss is zero.
* Recompute the largest number of nonordinary candidates per step after requiring nonempty progression intersection with the proposal and subtract this sum from $N$. This is extra. The helper unrestricted count $C$ cancels since the code subtracts $C-N$ from $C$ minus the new sum.

Both losses are obligatory if the proposal is present, including when the proposal itself is a progression. Therefore the tests never reject an actual member in a counterexample. For a pair proposal one may just use the ordinary loss. Within each alternative above subtract one witness debt, or the larger of the two triple debts in alternative two, to bound $T+U-D$. Keep a separate rawBest without subtracting debt for the next room computation. If a branch already has a raw upper bound no greater than the current debt-adjusted maximum it cannot increase either maximum. A node is cleared if $R+T+U-D+A+N\le B$ using these bounds. Otherwise repeat while room improves up to the iteration cap, then split on any undecided panel cell. A surviving exact staircase or node limit reports OPEN and prevents CLEAR. The hash table for marked prices compares all input fields on lookup.

## Replay

From this directory use Bash, g++ and Python 3.9 or later on Linux. A separate LLVM build path is provided for Apple Silicon.

    bash build.sh
    python3 -IB check.py 22:5 22:6

Arguments are n:h or n:h:i:j for centers in the residue $i$ modulo $j$ in the reflected half. A full success requires CLEAR for every residue. The SHA1 of stairs.cpp for this run is 879b0ac4bb1aa4734df405c3c917c0725cfdf38f. Earlier exploratory runs with a different missing-coverage sentinel must be discarded.
