# A common private-triple estimate for the four-member alternatives

For $22\le n\le24$ let $\mathcal F$ consist of distinct subsets of the interval $\{0,\ldots,n-1\}$. Two different members meet in a nonempty progression. For $X\in\mathcal F$ let $v(X)$ count the triples in $X$ which no progression inside $X$ contains. Each such triple belongs to no other member, since the intersection would span it. Define
\[
  W=\sum_{\substack{X\in\mathcal F\\ |X|\le4}} (8-v(X)).
\]
The [Arched](../agents/algebra/check42/arched.md) upper bound uses these same private triples, and counts regular members of size at least five. Consequently when $W\le w$, subtracting $5w$ from the initial target in fifths gives a sufficient test for the full family. [Onion](../agents/algebra/check42/onion.cpp) makes exactly this change. The common hull pivot exists by the same interval argument, whether or not any four-members occur. A run requires a successful result for each pivot from zero through $\lfloor(n-1)/2\rfloor$, by reflection. A higher reserve at any pivot suffices. Visit limits, timeouts, and unfinished searches confer no credit.

In the second and third alternatives for $k=4$ from [Rods](next279/algebra/rods.md) all members have at least four positions, and four-members meet in one or three positions. Denote their family by $\mathcal W$.

## One-point intersections only

If $h>4$, the sets in $\mathcal W$ have a common position $c$. Their three other positions are disjoint between sets, so $W\le8\lfloor(n-1)/3\rfloor$. If $h=4$, every point admits a four-member avoiding it. At most four of the sets contain any one point since that avoider hits all their disjoint petals. Counting through the positions of any particular four-member gives at most $1+4\cdot3=13$ sets, hence $W\le104$.

## Allowing three-point intersections when $h>4$

Partition $\mathcal W$ into classes under equality or intersection in three points. This relation is transitive because two three-subsets of the same four-set meet in at least two positions. Different classes use disjoint positions outside $c$. A singleton class costs at most eight on three positions. A larger class either extends a common progression triple $D$ or lies in a five-set. Indeed, begin with $D+x,D+y$. A set in their class not extending $D$ contains both $x,y$ and two positions of $D$, ruling out every third extension of $D$.

A class of $\ell$ extensions of $D$ uses $\ell+2$ positions outside $c$. For any four-set, there are at most two progression triples, by looking at the four choices of the omitted term or by the balanced-parts bound in [rank-six](../agents/algebra/rank-six.md). A crooked four-set therefore costs at most six. With $D$ normalized to $0,2,4$, only $-2$ and $6$ give four-term progressions. Of the other extension points only $-4,1,3,8$ give a second progression triple. All remaining rows cost five. Thus each such class costs at most $5\ell+2\cdot3+4=5(\ell+2)$.

A class without a common triple in a five-set can have at most three members. Otherwise the four possible omissions other than $c$ all occur. Every pair of the four other points would form an arithmetic triple with $c$. In the graph of these pairs color a point $x$ by the parity of $\nu_2(|x-c|)+[x<c]$. Every edge changes color since the two displacements either have opposite signs and equal magnitudes, or have the same sign with one twice the other. Even a triangle is impossible. Furthermore a class without a common triple cannot contain two four-term progressions. Those would both extend their shared triple, so their union normalizes to $0,1,2,3,4$. A third set omitting one of the shared terms must use $0,a,b,4$ where $1\le a<b\le3$. Its two prescribed intersections give $b=2a$ and $4=2b-a$, impossible. Thus the class costs at most $8+2\cdot6=20$ on four positions outside $c$.

Summing by classes proves $W\le5(n-1)$.

## The parity bound on 22 points, including $h=4$

Use incidence rows of $\mathcal W$ over $\mathbb F_2$. They lie in the 21-dimensional even-weight hyperplane. The dot product restricted to this hyperplane has the all-ones vector in its radical, so its rank is at most 20. The row Gram matrix has off-diagonal entries one and diagonal entries zero. Its nullity is at most one since every null vector has all coordinates equal. Consequently $|\mathcal W|\le21$.

Every four-member has cost at most five, except for a four-term progression with excess three or a crooked set with two progression triples with excess one. The following finite calculation bounds the sum of the excesses by 28. Run **python3 -IBu oddfoilw.py** in this directory, using threshold 2. [The program](oddfoilw.py) enumerates every four-set with at least two progression triples, joining two exactly when their intersection is a singleton or a progression triple. There are 170 vertices at $n=22$. Their weights in descending order are three for progressions and one otherwise. A greedy partition into independent color classes gives the sum of the first weights of the classes as an upper bound for a clique. In reverse color order, branch on its last chosen vertex and retain only its earlier neighbors. The stored cumulative bound includes every color still present. This covers the empty choice and all nonempty cliques. The [log](oddfoilw.log) reports maximum 28 in 2,805 calls. Hence $W\le5\cdot21+28=133$.

At $n=22$ the runs in [onionE2](evidence/evo01/results/onionE2) close pivots 0 through 8 with reserve 160. The separate [onionG3](evidence/evo01/results/onionG3) runs close pivots 9 and 10 with 133. [onionD2](evidence/evo01/results/onionD2) closes all pivots with 105. At $n=23$ the [onionA2](evidence/evo01/results/onionA2) reserve 56 applies to the one-point case with $h>4$. The other four-member alternatives and smaller members need separate checks.

