# A hit away from both anchors

Consider any family of distinct sets for which every two different members meet in a nonempty arithmetic progression. Fix a class $\mathcal C$ of members through $a<b$ and missing all positions of $J$. Suppose each member must meet a set $T$ disjoint from $\{a,b\}$, for example because $T$ is another member. A position $v$ in $S\in\mathcal C$ is called private here if $v\notin\{a,b\}$ and no arithmetic progression contained in $S$ contains $a,b,v$.

Let $O$ be positions outside the anchors known never to be private in the class. For each $v\in T$ form the minimal progression containing $a,b,v$,
$$P_v=[\min(a,v),\max(b,v)]\cap(a+\gcd(b-a,|v-a|)\mathbb Z).$$
Every progression containing the three terms contains $P_v$, since its step divides both differences. Let $L(O')$ be any upper bound on the size of a class with the same hypotheses and with all positions of $O'$ forbidden to be private. Then
$$
|\mathcal C|\ \le\
\max\left\{|T\setminus(J\cup O)|,\
\max_{\substack{v\in T\setminus J\\P_v\cap J=\varnothing}}
 L\bigl(O\cup(P_v\setminus\{a,b\})\bigr)\right\}.
$$
Use zero for an empty inner maximum.

Indeed, if each hit of $T$ is private, choose one per member. No two can agree, since the common intersection would span that position together with $a,b$. In this case there are at most $|T\setminus(J\cup O)|$ members. Otherwise some $v\in T$ is spanned with the anchors in some member $S$. Then $P_v\subset S$ and $P_v$ misses $J$. Each point of $P_v$ other than the anchors is already spanned in $S$. If it occurs in a different $S'\in\mathcal C$, the intersection $S\cap S'$ spans it with the anchors as well. This proves the second case.

The result has no size assumption on the members. For crooked rows the [occupied-label bound](../../../../independent/lockcover.md) supplies $L$. It may be evaluated with any subset of the enlarged occupied set. In particular one may ignore $J$ in the evaluation of $L$ while retaining the test $P_v\cap J=\varnothing$. The estimate holds for every eligible $T$, so one may take their minimum, or iterate with an enlarged occupied set when the corresponding alternatives need to be distinguished. If some named rows are charged separately and removed for the calculation of $L$, they need to be included in $L$ in the second case, and the original $O$ for the full class is used in the first case.

## Application to the eleven classes

In the [partial four-member split](spur4/README.md), a class counted in $G$ has anchors one from each petal of $Y,Z$ and misses $c,x$ and all earlier petals. A proposed $T$ can miss both anchors, and so can $H$. The lemma applies to each such witness. Likewise a class counted in $X$ may have both anchors outside $H$. This extends the matching obstruction for four-member classes to their larger members.

For an inexpensive first pass precompute the progression masks and cache $L$ on the enlarged occupied sets. For each order of the petals apply the lemma separately to the four cells, add the upper bounds and take the least sum. At a later pass one can apply the full version, including witness removals, when calculating the private labels of each cell.
