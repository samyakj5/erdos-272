# Four-members with no partial trace on a two-point intersection

Let $\mathcal W$ be the four-element members of a family as in [Onion](onion4.md). Assume that whenever two members of $\mathcal W$ meet in a pair $P$, every member of $\mathcal W$ contains either both positions of $P$ or neither. The assertion concerns only four-element members. Call the resulting distinct pairs twins, and let $t$ be their number.

## A rank bound

Two different twin pairs cannot share a point. Indeed both rows witnessing the first pair would then contain the second pair as well. Let $M$ be the zero-one incidence matrix of $\mathcal W$ on the $n$ points over the reals. The two columns of each twin pair are equal. For each twin pair $P$ write $e_P$ for this common column. Consider
\[
  G=MM^\top-\mathbf1\mathbf1^\top-\sum_P e_Pe_P^\top .
\]
Group the rows by their exact collection of contained twin pairs. Between different groups the matrix $G$ is zero. Intersections of size one contain no twins. Intersections of size two contain exactly one twin. An intersection of size three forces the same twins on both rows since a row can differ from the other in just one position and twins cannot be split.

* A row with two twin pairs constitutes its own group, with diagonal entry one.
* Among rows with no twins, being equal or meeting in three positions is an equivalence relation. Two three-point intersections within a common four-set overlap on at least two positions, and a two-point intersection is excluded in this group. Each class therefore contributes a block $I+2\mathbf1\mathbf1^\top$.
* In a group with exactly one pair $P$, remove $P$ from each row. The resulting distinct edges form a simple graph. Its edge-by-vertex incidence matrix has Gram matrix exactly this block, with diagonal two. Every vertex of degree at least two completes $P$ to a three-term arithmetic progression, by intersecting two incident rows. There are at most three such vertices, the possible midpoint and the two possible extensions. In any real dependence of the edges the coefficients incident to leaves must vanish. The remaining edges lie on at most three vertices. The triangle has independent incidence rows over the reals, since its three vertex equations force alternating coefficients and then twice the first coefficient to be zero. Its subgraphs also have independent rows.

It follows that $G$ is positive definite, hence so is $MM^\top$. Thus $|\mathcal W|\le n-t$. If $t=0$ and $n$ is even, [OddRows](../kernel/Conjectures/Erdos272/OddRows.lean) gives the stronger $|\mathcal W|\le n-1$ in the odd-intersection case. In particular $|\mathcal W|\le21$ for $n=22$.

## Weight

As in [Onion](onion4.md), put $v(X)$ equal to the number of triples not spanned by a progression in $X$. For a four-set that is itself an arithmetic progression the weight $8-v(X)$ is eight. Otherwise it is four plus the number of three-term progressions inside. There are at most two such progressions, since the only possible midpoints are the two interior positions and a choice of two different progressions at the same midpoint would require at least five positions. Thus the excess over five is at most three for a progression, one for a nonprogression with two progression triples, and nonpositive otherwise.

[twinfoil.py](twinfoil.py) enumerates just the rows of positive excess. It uses the same weighted coloring bound as the odd-intersection search, permitting two-point meetings but deleting all vertices meeting a newly witnessed twin in exactly one position. It also rejects a new twin split by any previously chosen row. The property persists on taking a subfamily, so ignoring the remaining nonpositive rows is safe. The [log](twinfoil.log) gives 28 for 22 points after 134,605 calls. The count and weight together give $W\le5\cdot21+28=133$ if all members have at least four positions. The [onion runs](onion4.md) therefore suffice for this subcase. The remaining minimum-four subcase admits three four-element members $Y,Z,T$ with $Y\cap Z=\{c,x\}$ and $T\cap\{c,x\}=\{c\}$. The rank argument and weighted search above are external. The odd-intersection rank bound alone has been checked in Lean.
