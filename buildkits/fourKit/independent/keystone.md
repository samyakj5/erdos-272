# Counting rows with a single free point

Let $\mathcal F$ be a family of subsets of an integer interval, with the intersection of any two distinct members a nonempty arithmetic progression. Call a member crooked if it is not a progression. The estimates below apply for any board size. The accompanying bit implementation works up to 62 points.

## The anchored inequality

Fix two positions $a<b$ of gap $g$. In any subfamily of crooked members through both anchors, assume at most $m$ board positions other than the anchors are available, and denote its number of triples by $T$. Let $W$ be an upper bound on the number of distinct possible labels $z$ for a member
$$X=P\cup\{z\},\qquad a,b\in P,\quad |P|\ge3,\quad P\text{ an AP},$$
where no AP contained in $X$ spans $a,b,z$. The labels need only be bounded for the subfamily in question. If the subfamily has size $s$, then
$$2s\le m+T+W+\eta(a,b).$$

Here is an explicit choice of $\eta$. Use board coordinates $0,\ldots,n-1$. Let $D$ run through the divisor ideals of divisors of $g$ larger than one. In counting ideals, ignore the divisor one. Put $d(D)$ equal to the number of divisors of $g$ outside $D$ with at least two prime factors **of different values**, all proper divisors larger than one lying in $D$. For $h\in\{1\}\cup D$ let $p_h$ count the primes $q$ with $hq\in D$. Take the maximum, including the empty ideal, of

$$2d(D)-\sum_{u\in D}\varphi(u)+
\sum_{h:p_h>0}(2p_h-1)\big([a\ge g/h]+[n-1-b\ge g/h]\big).$$

For a proof, in each member $X$ take $A_X$, the union of progressions in $X$ through both anchors. All positions in $X\setminus A_X$ occur in no other member of the subfamily. Pay up to two units per row from these points, using them once each. If $A_X$ is a progression there is at least one such point. When only one is available the missing unit is paid from $T$ or $W$. In the latter case the singleton marks from different rows are distinct by privacy.

Allow two units in full to each row with $A_X$ crooked. In these rows the restriction to $[a,b]$ is a union of rays of orders dividing $g$, where the order-$u$ ray is the progression from $a$ to $b$ at step $g/u$. Let $D$ consist of all the orders greater than one present among these rows. The $\varphi(u)$ points of reduced denominator $u$ in the normalized segment for each such order all lie in a progression through both anchors and cannot be paid as private points. This accounts for the subtraction above, even if just one row realizes an order.

For a nonpure trace take a minimal missing divisor of the least common multiple of its maximal orders. It has two distinct prime factors since every prime power dividing the least common multiple divides one of the orders. All proper divisor rays are present. The missing ray cannot occur elsewhere, since the intersection would then contain the proper divisor rays and hence their progression hull, which is the missing ray. Nor can another row lack it while containing all those proper divisor rays. This gives at most $d(D)$ rows.

In the remaining rows the trace has a single maximal order $u$. The maximal step-$g/u$ segment through the anchors fails to exhaust $A_X$. Choose a point of $A_X$ outside this segment. It is exterior to $[a,b]$. Of the anchor progressions reaching this point, choose one of order $h$ maximal under divisibility. Its order is a proper divisor of $u$. In each group with this $h$ and side there are at most $p_h$ rows. Indeed for two rows of orders $u,v$ the nearer selected point belongs to both, by the consecutive extensions at step $g/h$. The intersection has trace order $\gcd(u,v)$ and reaches it. By maximality in the nearer row $\gcd(u,v)=h$, so the ratios $u/h$ are pairwise coprime. Each has a prime divisor counted by $p_h$. A nonempty group uses the first exterior point at distance $g/h$, which was unavailable for private payments. These first points are distinct across groups. This proves the bound. The construction refines the [fixed pair count](../agents/pairs/fixed-pair.md) using the [divisor-ideal argument](../agents/algebra/plus.md).

## What an ordinary interval forbids

Write $[L,R]$ for the union of the actual step-one progression members of size at least three. They have a common integer $p$. Consider all endpoint cells $(s,t)$ with $L\le s\le p\le t\le R$. A cell is covered when its interval is a subset of some actual ordinary member. Suppose at most $Z$ are uncovered, and at most $E$ more are covered but absent.

To bound $W$, enumerate every progression $P$ as above and every point $z$ outside it. Discard regular $P+z$ and discard a candidate if $X$ contains the arithmetic hull of the two anchors and $z$. The hull uses step $\gcd(|a-b|,|a-z|)$ between the extreme terms. Count a surviving $z$ once per anchor pair. The following further deletions are safe.

* The trace of $X$ on $[L,R]$ must be nonempty. Count cells disjoint from $X$ by the product of the number of starts and ends between $p$ and the nearest hits, excluding the hits. Every such cell is absent.
* Each consecutive triple $u<v<w$ of this trace with unequal gaps forces all cells containing $[u,w]$ uncovered. Otherwise the trace on an actual ordinary interval has three consecutive terms with unequal gaps. The union of these rectangles must have area at most $Z$. This union is disjoint from the preceding empty cells, so their combined number is at most $E+Z$.

Scan the triples in order. Their start cutoffs $\min(p,u)$ and end cutoffs $\max(p,w)$ are nondecreasing. At each step add just the new starts times the eligible ends. This is the area computation in [keystone.cpp](keystone.cpp). The value for each partner returned by [keystone.py](keystone.py) includes the divisor-ideal allowance.

## From a pair to a star

Suppose a point $c$ has an avoiding member $B$ of size $h$. Every crooked row through $c$ hits $B$. Assign it to its first hit, choosing the order of $B$ freely. For partner $x$ with $i$ earlier positions, $m=n-2-i$. Write $q_x=W_x+\eta(c,x)$, ordering the anchors within the definition. Applying also the fixed-pair bound $s\le m$, and summing, gives
$$2R_c\le T_c+\sum_{x\in B}(m+\min(m,q_x)).$$
The triple term occurs once. Choose the ordering by increasing $q_x$ and replace these ordered values by the $h$ largest on the entire board other than $c$, still in increasing order. Each order statistic can only increase. In particular the actual avoiding member need never be guessed. This is an upper bound for the entire star and can be used independently of the other assignments.

This is a counting lemma. It does not on its own prove the conjecture or assert that any specific range has been kernel checked.

