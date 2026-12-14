# Pair estimates for k=4 and an avoiding size h of 5 to 12

Use the ordinary cells of [Keystone](keystone.md), the budget conventions of [Corr](../agents/algebra/corr.md) and [Rods](../agents/algebra/rods.md), on boards of size 21 to 60. This additional upper estimate in **masonry.cpp** is called by **fern79.py** and **fern80g.py**. Only its value at charge threshold one is used. Every vertex except $c$ has a witness of size at most four missing that vertex and containing $c$. Every row missing $c$ has size at least $h$. Use $S=4$ in branch one and $S=5$ in branches two and three. All rows currently billed are crooked, of size at least $S$.

## The three bounds through two anchors

For two anchors $x<y$ and $i$ earlier excluded positions, charge each first-hit class of minimum size $K$ the smallest of the following three numbers.

1. Use $n-i-K+1$ plus one possible correction from the [pair-size calculation](../agents/pairs/gap22/paircost/README.md). The implementation uses only the necessary gap and the availability of the two extreme positions $x-(y-x)$ and $y+(y-x)$ on the complete board. There is no exception for $K\ge7$.
2. Use $\lfloor(n-2-i+\eta+W)/2\rfloor$ from Keystone, since there are no triples. For the free-label set enumerate APs containing the two anchors of length at least $K-1$, adjoining one point. Omit the two extensions that give an AP. Discard extensions failing the hull, ordinary absence or uncovered-cell tests of Keystone. Extra labels from cases with a spanning progression are harmless. A bit union counts each remaining label once.
3. For a covered pair take the union of ordinary members covering it. The trace of every billed row on this union is an AP since all constituent APs agree between the anchors and hence have the same step. Extend this section maximally with the same step. A crooked row has at least one position outside the extended section. Charge it there. At any such position $t$ the trace orders form an antichain in the divisors of $g=y-x$ by the argument of Rods. If the position is shared, all these orders are multiples of $g/\gcd(g,t-x)$ by the AP intersection. Thus the cap at $t$ is the divisor width of $\gcd(g,t-x)$, the maximum number of divisors having the same number of prime factors with multiplicity. For a single charge this bound still holds.

For the third test put $l=\min(p,x)-L+1$ and $r=R-\max(p,y)+1$ in the ordinary union $[L,R]$. If $l,r>0$ and $lr>z$ the pair is covered. If the union through it leaves $a$ left positions and $b$ right positions of $[L,R]$ unused, the omitted strips give $ar+(l-a)b\le z$. When $p\le x$ the right strip is empty, and when $p\ge y$ the left strip is empty. This proves the loop in **ordinary** which maximizes the sum of widths outside the union. Otherwise the cap $n$ suffices by the fixed-pair theorem. The three bounds are independent minima, so no overlapping savings are added.

## Averaging the orders

At a root $x$ whose rows must meet a list of at most $w$ other points, pad the list with distinct allowed points to length $w$ if necessary. Average the first-hit charge over all orders. Each possible partner receives the sum of its pair fees at exclusions $i,\ldots,i+w-1$ divided by $w$. Maximize the sum over $w$ distinct partners, then round down. This is **hits**.

For disjoint lists of sizes $v,w$ that are both hit, use the average over the two independent orders. The pair $x,y$ has average cost $\sum_{a<v,b<w}F(x,y,i+a+b)/(vw)$ where $F$ is the minimum fee above. For $v=2,3$ bound the numerator for each pair of first-list points by the best common choice of $w$ other positions, relaxing the exclusion of the rest of the first list. Each first-list term occurs $v-1$ times, giving the maximum such numerator divided by $2w$. This is **box**.

## Splitting the measured rows

Through $c$ take first hits in an $h$-member avoiding $c$ at threshold $S$. For the other rows the threshold becomes $h$. All subsequent charges below concern only those other rows. Any root after $c$ has at most three partners by using its four-avoider and deleting $c$.

* In branch one, any shorter member contains both $c$ and $u$, where $u$ has minimum avoiding size four. If a pair occurs or there are at least two triples, charge rows through $u$ with one previous exclusion. In the absence of the pair, rows also missing $u$ contain the two other labels of any two triples. Use one fixed pair with two exclusions. The ordinary short-member reserve stays in force.
* For one triple as the only shorter member, its other two positions after $c$ suffice as roots with respectively one and two exclusions. Since these roots are different, the sum is also bounded by the top two different root costs at one exclusion. Use the smaller of these two bounds. Recover **gain** from Corr less one to pay for the triple.
* With no shorter members in branch one, two four-members have overlap two, including $c$. Use their other common point as first root, then the two disjoint petals of two points with two exclusions. Recover **gain** in full.
* Branch two uses two four-members with only $c$ common, giving two disjoint lists of three following the exclusion of $c$. Branch three uses overlap three. Charge the other two common points in order, then the two singleton petals after three exclusions. The separate four-member reserve of Rods applies throughout these last two branches.

For each box on which this is used, **quick** checks all exterior splits and the caller checks all arm differences of the appropriate parity. The box upper endpoints are used for the two missing-cell allowances. No ordinary or other regular saving is charged further in this gate.
