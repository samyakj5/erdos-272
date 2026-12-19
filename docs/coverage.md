# Why the middle cases cover every family

For $22\le n\le299$, let $B(n)=\binom n2+\lceil n/4\rceil$. Assume that an admissible family $\mathcal F$ on $[n]$ has more than $B(n)$ members. Here is how to assign it to a case **before** inspecting any numerical result. The argument uses the preliminary bounds in §§2 and 5 of the [paper](../paper/Erdos-272.pdf). It does not assume the upper bounds being tested within the cases.

## Choosing the two sizes

1. By the [common-point bound](../paper/tex/star.tex#L101), no point belongs to every member. No member is empty, since there is a second member and their intersection is nonempty. A singleton would force a common point.
2. For each $x\in[n]$ put $m(x)=\min\{|A|:A\in\mathcal F,\ x\notin A\}$. The minimum exists by step 1. Choose $c$ maximizing $m$, then $d$ maximizing it **among points other than $c$**. Put $h=m(c)$ and $k=m(d)$. We allow ties, including $h=k$. A member of size below $h$ contains $c$, and one below $k$ contains both $c$ and $d$. There is a member of size exactly $k$ missing $d$.
3. The [preliminary estimate](../paper/tex/pairs.tex#L157) gives at most one two-element member and $h\le H_n=1+\lfloor n/2\rfloor$. With no two-element member all minima are at least three. If the unique pair is $\{x,y\}$, every member missing $x$ or missing $y$ has size at least three. Thus at least two minima are at least three in either case. This proves $3\le k\le h\le H_n$.

The pair restriction and the height estimate are substantive inputs. See the [public Lean check](inputs-ci.md) for the relevant theorems and for the precise limits of the formalized reduction.

## Choosing the alternative

For $k=3$, §5 separates $h=3$ from $h>3$. For $k\ge4$, let $\mathcal G$ be the members of size $k$. Two distinct members of $\mathcal G$ have intersection size between $1$ and $k-1$, inclusive. Use the [witness alternatives](../paper/tex/large.tex#L1206) in this order.

| Test | Alternative |
| --- | --- |
| A member has size below $k$, or two distinct members of $\mathcal G$ have intersection size in $[2,k-2]$. | $j=1$ |
| The first test fails and all distinct pairs in $\mathcal G$ meet in exactly one point. | $j=2$ |
| The first test fails and some pair in $\mathcal G$ meets in $k-1$ points. | $j=3$ |

After the first test fails the only possible sizes are $1$ and $k-1$, which differ. This proves disjointness and exhaustiveness. A choice between tied points can change the witnesses. The comparisons must work for the actual witnesses selected, so uniqueness of the witnesses is unnecessary.

**An intermediate intersection need not split.** Suppose there is no smaller member and $I$ is an intersection of size $2$ through $k-2$. A split requires a member $Z\in\mathcal G$ with $0<|Z\cap I|<|I|$. If $h>k$, all members of $\mathcal G$ contain $c$. Choose $x\in I$ different from $c$. A smallest member avoiding $x$ has size at most $k$ by the choice of $d$, hence exactly $k$. It contains $c$ and misses $x$, giving a split. When $h=k$ this inference is unavailable. The unsplit case remains in $j=1$. See the [separate treatment in §9](../paper/tex/coverage.tex#L274) and the [incidence bound](../paper/tex/middle.tex#L114) for its stated range. In particular, the unsplit case at $k=6$ on 35–53 is included even when an intermediate intersection exists.

## Which comparison applies?

The [range table](../paper/tex/coverage.tex#L4) can be read as a decision procedure. At $k=3$ use the equal case or the four rows for $h>3$ there. At $k\ge4$ take the **union** of the [height bounds](../paper/tex/large.tex#L1570) and the [other large-minimum ranges](../paper/tex/large.tex#L2323) first. The complement is exactly the following list.

| $k$ | $n$ | Upper endpoint for $h$, starting at $k$ | Reference |
| --- | --- | --- | --- |
| 4 | 22–69, 70–149 | $H_n$, 10 respectively | [Size four](four.md) |
| 4 | 182–209, 210–257, 258–299 | 11, 12, 15 respectively | [Size four](four.md) |
| 5 or 6 | 22–59 | 10 | [Size five](five.md), [size six](six.md), [pivots](pivots.md) |
| 5 or 6 | 60–79 | 10 | [Appendix B and the other two alternatives](middle-60-79.md) |
| 5 or 6 | 80–149 | 10 | [Appendix A](middle-80-149.md) |

For example, all $k\ge7$ and all $k\ge5$ with $n\ge150$ are in the union. The gap at 150–181 for $k=4$ is also in that union. For smaller boards the height bounds begin at 11 except at $k=4$ below 70. These observations give the first and last three rows. The other height thresholds at $k=4$ are 12, 13 and 16, giving the second row.

For $k\ge7$, the [case reader](geometry-cases.md) identifies the separate estimate or the exact geometry output line assigned to $(n,k,h,j)$. It compares the indices of the grouped tests with the public outputs.

An interval pivot always exists. The largest left endpoint of the members is at most their smallest right endpoint, since even the two members attaining these endpoints intersect. A reflection sends every point $x$ to $n+1-x$. Reflect the entire family, the witnesses and the pivot together. One cannot reflect the pivot and centre independently. When a computation subdivides a case, follow its actual integer parameters through the children. The written bounds must justify every discarded child and every use of a conditional estimate. See [§9 on subdivisions](../paper/tex/coverage.tex#L263).

## What can be checked independently?

* Run `python3 -ISB examples/partition.py` from the repository root. It checks the parameter ranges, including the identity $1{,}076{,}196+2{,}704+1{,}408=1{,}080{,}308$ for $k\ge4$. This counts $(n,k,h)$ once across the three alternatives. It does not count the families.
* The [conditional Lean reduction](../buildkits/Lean/supplement/Lean272/MiddlePartition.lean#L297) makes the remaining hypotheses explicit. The [recorded runs](logs/README.md) check the listed numerical inputs. [REPLAY.md](../REPLAY.md) gives the commands and expected outputs. The mathematical argument connecting the cases to those inputs is a separate part of the proof.
* $n=21$ uses a [separate certificate](small.md). The [endpoint axiom report](axioms.md) covers the two outer ranges and the asymptotic statement.
