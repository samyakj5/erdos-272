# Grouping the single-label records

This checker treats the [shorter-member branch](../floor/README.md), with [the forced-coverage inference](../drift/README.md), for $34\le n\le52$. It uses exactly the same inequalities. This note explains the accelerated implementation.

## Coarse allowance

Initially use
$$R\le h(n-3)-\binom h2+2,\qquad
T+U\le \max(6(n-h+1)+1,3(n-h+1)+n).$$
For the last inequality, the unique triple can be charged by its two noncentral vertices, each with three partners. Otherwise use one vertex with three partners and the $n-1$ estimate in the base note, allowing one extra for a pair. The price $n-h+1$ follows from the fixed-pair theorem with $n-1$ positions available and at most one correction. This bounds the combined deficit before any filtering. Sometimes it clears the panel immediately.

At each step $d\ge2$, list the potential regular cells separately by residue. The largest count on one residue is capacity. This gives the same nonordinary allowance as nonordinary in the driver. The ordinary panel and both deficit tests are the ones in the base note.

## Cores

Take each progression $P$ of endpoints $i,j$, step $d$, having length at least $K-1$ where $K=4$ if $c\in P$ and $K=h$ otherwise. Enumerate its possible extra terms $z\notin P$ as a bit mask. Exclude $c$, the two immediate extensions giving a progression, and terms such that $P\cup\{z\}$ does not span $p$. The class through $c$ prices only anchor pairs containing $c$, and for each such pair the core itself contains $c$.

For anchors $x<y$ in $P$, precompute those $z$ that are spanned in $P\cup\{z\}$. The midpoint of $x,y$ qualifies when integral. For each proper multiple $e$ of $d$ dividing $y-x$, include the first position of the progression through $x,y$ at step $e$ beyond either end of $P$. Indeed a progression through $x,y,z$ has at least two consecutive terms from $P$, except possibly when $z$ is their midpoint in a three-term progression. The consecutive pair forces a step divisible by $d$. If $z$ is internal to $P$ on this grid it already belongs to $P$, and if external it must be the first outside on the chosen step. Immediate extensions of step $d$ are already excluded. Every position described does yield a spanning progression. Consequently the mask union over surviving records without this property is $W$, and summing cardinalities of surviving spanned records gives $L$. In fees the extra removal from $W$ of all positions forming an arithmetic triple with the anchors is redundant.

## Bitwise nonordinary loss

The routine support computes the nonordinary loss for every possible $z$ simultaneously. For one nonordinary candidate $Q$, the trace $J=P\cap Q$ is empty or a progression. If empty, the record excludes $Q$ exactly when $z\notin Q$. A singleton trace excludes nothing. Otherwise the only forbidden situation is $z\in Q$ without $J\cup\{z\}$ being a progression. An acceptable addition to a progression of length at least two is an immediate extension or, for length two, the integral midpoint. This gives a mask of all forbidden additions.

For one residue, start with capacity minus its number of candidates and add its forbidden masks. For each label this computes capacity minus the number of compatible cells on that residue. Take the minimum over nonempty lists and sum across positive-capacity steps. Each machine word stores one binary digit for each candidate label, with ripple carry for masked increments and addition. The comparison updates from low to high digit and lets a more significant difference override all earlier differences. Each residue has at most $\lfloor 27^2/4\rfloor=182$ candidates because it is an interval grid of at most 26 terms whose hull contains $p$. Thus nine bits suffice. There are at most 1,687 nonordinary progressions of length at least four on a 52-board even without the pivot restriction, so twelve bits suffice overall. The resulting table accepted lists additions with nonordinary loss at most each threshold from 0 to 127. For larger thresholds one may omit this filter.

## Per-node label filters

Let $l\le p\le r$ be the nearest terms of $P$, using $-1,n$ when absent. The value rejected at $(l+1,r)$ counts possible ordinary cells missed by $P$. It decreases with $l$ and increases with $r$. If this count exceeds room, the addition must lie sufficiently near $p$ to lower the miss count. The two threshold scans in fill construct the allowable interval of additions by monotonicity. Every record whose nonordinary loss individually exceeds room can likewise be discarded when its count is tabulated. For $z$ outside the open interval $(l,r)$ the ordinary loss is unchanged, so require the sum of losses to be at most room whenever the remaining nonordinary threshold is tabulated. Where a sum test is omitted the separate tests remain valid.

If a guaranteed ordinary interval contains two terms of $P$, then its trace on $P$ is a progression of step $d$. Inside the interval an addition is possible only at an immediate extension of the trace, or its midpoint when there are just two trace terms. A step-$d$ extension lying inside the interval would belong to $P$ or immediately extend all of $P$. Both are already excluded. Thus any surviving addition inside must be a midpoint of consecutive terms of $P$. For each known covered consecutive pair from $P$, the guaranteed intervals containing that pair have union extending between the two extremal guarantees in the base note. All include $p$. Their full union has guaranteed extent from $l(z+d)$ for the first covered pair $z,z+d$ to $r(b)$ for the last $b,b+d$, using the base coverage notation. Discard all additions within that extent except possible midpoints. At a surviving midpoint $v$ discard it also if $v-3d/2$ belongs to $P$ and is known co-covered with $v$, or symmetrically for $v+3d/2$. These are exactly the tests used in fill.

## Four-members and stopping

List the four-member candidates through $c$ by treating progression candidates separately. In a crooked candidate $\{c,a,b,d\}$ with $a<b<d$, any three terms co-covered by an ordinary member must form a progression. If the ordinary member covers all four then the candidate is impossible, and otherwise the triple is the entire intersection. Thus the pairs among $a,b,d$ form a triangle in the graph neighbours, which tests each corresponding triple with $c$. The additional test on $a,b,d$ checks a possible co-covered triple without $c$. List all regular four-member candidates directly. Apply the pivot condition and the debt cutoff when enabled. A harmless duplicate is allowed. Use these candidates to upper-bound degree as in the base note. They give the same cap on height before using its separate one-exclusion bound.

In paired the target is the remaining allowable value of $U+T-D$ after the upper bound on $R$. If a choice is already below target by its simple price, or after paying a required debt, omit the more detailed price. If any alternative still has a possible price over target during the scan, a safe coarse upper bound on $U+T$ can be returned for further deficit filtering. The coarse bound uses the simple price before debt for all single-triple choices. For multiple triples through the same pair of roots it uses either the $n-1$ bound or the largest one-exclusion price plus the viable triple count. A choice skipped because an existing adjusted bound is larger cannot affect the coarse upper bound. Only a complete exclusion or a valid coarse bound at most target clears the node. Iterate at most three times before using coverage inference or the binary split.

The array limits can also be checked from $n=52$. All progression cores together are at most the 4,888 progressions of length at least two with an explicit step, using
$$\sum_{d=1}^{51}\sum_{k=2}^{1+\lfloor51/d\rfloor}(52-(k-1)d).$$
Weighting the same sum by $\binom{k}{2}$ gives 384,932 anchor-pair occurrences. The four-member list has at most $\binom{51}3+4\cdot17=20,893$ entries. The cache verifies all fields of a matching key.

## Replay

Use stairs.cpp with SHA1 8e4e7a392baf019acb85b466bf54ad680b730f91. Run from this directory with Bash, g++ and Python 3.9 or newer.

    bash build.sh
    python3 -IBu check.py 34:5 40:9 52:10
    python3 -IBu check.py $(python3 -IB list.py 0)
    python3 -IBu check.py $(python3 -IB list.py 1)

The first three cases are recorded separately in whole.log and high.log. The other runs are all0.log and all1.log. Coverage below 34 uses [floor](../floor/README.md) and [level](../level/README.md) directly.
