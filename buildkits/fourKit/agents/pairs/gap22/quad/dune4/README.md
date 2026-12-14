# Shorter members when both largest avoider minima equal four

This checker covers intersecting families with progression intersections on a board of $n$ consecutive positions, with largest and second largest avoiding sizes both four. Suppose some member has fewer than four terms and at most one member has size two. A successful check proves
$$|\mathcal F|\le\binom n2+\lceil n/4\rceil.$$
A minimum avoiding size is assumed defined at each point. In particular there is no singleton member. All members shorter than four contain the same two positions, since both chosen positions attaining four must belong to them. When there is only one shorter member of size three, every position of this triple has minimum avoiding size exactly four.

Use the [staircase and pair estimates](../floor/README.md), [grouped candidates](../cruise/README.md), [mandatory hits](../pulse/README.md) and [fixed step choices](../spark/README.md). The allowance for $R$, the crooked members of size at least four containing the chosen root $c$, now uses four partners. The avoiding class $U$ also has minimum size four. Both therefore allow each of the exceptional four-term shapes in the free-pair estimate. In the pair prices the number of available positions is $n$ for $R$ and $n-1$ for $U$, with the latter excluding $c$. The tests on ordinary and nonordinary progression members now use size at least four everywhere.

## Orienting the short members

First choose the common hull pivot $p$, then choose $c$ as follows. Finally reflect if necessary so $c$ lies in the tested half of the board. Each of the conditions below is preserved by reflection.

* With the pair $\{c,x\}$ present either orientation is possible. All shorter members contain both labels. Every four-member missing $x$ contains $c$.
* With at least two triples and no pair there is a common pair. If each label of this pair occurs in a four-member missing the other, orient it as $c,x$ with $c$ no farther from $p$ than $x$. This is the ordinary two-triple case. Otherwise orient it so that no four-member contains $x$ while missing $c$. This is the case handled by hard.
* If the only shorter member is $S=\{c,x,y\}$ and some four-member meets it in one position, take $c$ to be such a position nearest to $p$. If none does, take $c$ nearest to $p$ among the three labels.

Write degree at $x$ for the three-partner bound on the class of $U$ containing $x$, and height for the corresponding bound with one additional exclusion. As in the base note these include the bound from counting free pairs. The three-partner bound is used only when some four-member through $c$ misses $x$. This is automatic in the pair and ordinary two-triple cases. In the single-triple case each of $x,y$ has such a witness. Either a four-member meets $S$ only in $c$, or all four-members meet $S$ in at least two labels, so a witness missing one must contain the other two. For hard the separate four-partner bound degree4 is always used. The same preliminary bound also applies if a four-member missing $x$ contains $c$, by padding three partners to four.

Let $T$ be the number of shorter members. The initial estimate
$$U+T\le\max(6(n-3)+1,4(n-3)+n)$$
uses two sets of three partners in the single-triple case, at most four partners for the common label in the other cases, and the $n-1$ bound in the base note for triples plus avoiders missing both common labels. The unique pair can contribute one more. The common cap $n-3$ for a pair in $U$ follows from the minimum-size theorem with $n-1$ available labels.

## Lists for the four-member avoiding the root

For every possible $H$ of size four missing $c$, require its span to contain $p$ and apply individual compatibility and debt tests. The enumeration chooses its increasing terms $a,b,i,e$. If $i\le r(a)$ then $i=2b-a$ is necessary, and if $e\le r(b)$ then $e=2i-b$ is necessary. These are the two bit filters in estimateRoot. The masks of admitted terms omit $c$. The receipt index
$$a+\binom b2+\binom i3+\binom e4$$
is the ordinary rank in colexicographic order and is below $\binom{40}4<100000$. These receipts begin at index 800000 so are separate from the previous ones.

For this $H$, let $r(H)$ be the smaller of the current bound on $R$ and the bound by hits of the four partners of $H$, and $d(H)$ its mandatory debt. Keep maxima of $r(H)$ and $r(H)-d(H)$ over all such members. Also take maxima subject to containing one or two prescribed positions. These are respectively rcap and net, or rcapPair and netPair. When $H$ is constrained to any such class and another obligatory debt is $D_0$, an upper bound on $R-D$ is the smaller of the class's adjusted maximum and its raw maximum less $D_0$.

## No four-member contains x without c

This case has at least two triples. A four-member $H$ missing $c$ also misses $x$, hence contains every outer label $y$ of a triple $\{c,x,y\}$. Propose $H$ from the list above and require two or more individually viable outer labels in it. Their number $t$ bounds $T$. For any two actual labels $a,b$ of this kind the portion of $U$ missing $x$ is at most $V_1(a,b)$. Together with $T$ it is also at most $n-1$ as proved in the base note.

Each crooked avoider containing $x$ must hit $H$ and has size at least five. In the first-hit charge through $x,y$ with $j$ earlier partners, also use $n-5-j+\eta(5,x,y)$ by the minimum-size theorem, since there are $n-1-j$ available labels. The smaller of this averaged first-hit bound and degree4 bounds this class. Bound $R$ by the hits of this same $H$. Deduct the largest of the debt of $H$, the two triple debts and the cost of barring all regular four-members containing $x$ but not $c$. This last cost counts all such possible ordinary cells, plus the drop in nonordinary capacity after removing such cells at each step, respecting any fixed choices. A forbidden fixed progression makes that alternative impossible.

If these tests discard every such choice the node may proceed using only the other cases. If any remains the routine returns a coarse valid bound on the whole deficit, without assuming this case.

## Remaining cases

Use the pair, multiple-triple and single-triple estimates of [the base calculation](../floor/README.md) with the following refinements.

In the pair and ordinary multiple-triple cases, there must be an $H$ containing $x$, so use the restricted root maxima above. The ordinary multiple-triple case also requires $x$ at least as far from $p$ as $c$. Use the three-partner bound at $x$ for this case. The unionwide screening uses the weaker four-partner bound without a distance test, since hard has not yet been ruled out at that stage.

When $S=\{c,x,y\}$ is the only short member, a possible $H$ must contain both $x,y$ or one which is at least as far from $p$ as $c$. Use the largest of the corresponding restricted maxima. If a four-member $Y=\{c,a,b,d\}$ meeting $S$ only in $c$ exists, test each of the twelve first-hit orders on $\{x,y\}$ and $\{a,b,d\}$. Each order pays $V_{i+j}$ with indices starting at zero. Keep the minimum and the simple degree-plus-height bound. Also require some allowed $H$ intersecting $Y$ in a nonempty progression. Combine the price with $r(H)$ and deduct the largest of the three mandatory debts of $S,Y,H$. This is cross. Otherwise the choice of $c$ implies that every four-member meets $S$ in at least two positions. Use the two overlapping witnesses of the single-triple estimate, and the restricted root bound for $H$ containing both $x,y$. Add one for the single triple in both alternatives.

In paired, scores which use a restricted root bound are stored relative to the current unrestricted bound on $R$. They are used to clear a node only by the direct total-size comparison. A separate coarse bound on $U+T$ ignores the restricted-root improvements and all charged debts. Only the coarse value is used together with an independent bound on $R-D$ or the registered-pair inequality of [the overlap note](../ascent/README.md), or for the next deficit allowance.

## Replay

Use stairs.cpp with SHA1 897734571cef7c07d2bedf6fa3f0c1eb6a405862. Each complete success requires CLEAR.

    bash build.sh
    python3 -IBu check.py 22:4 23:4 24:4

A node limit, rejected parameters or OPEN are not a certificate. The optional center split syntax is n:h:i:j as before. No trusted external solver is used.
