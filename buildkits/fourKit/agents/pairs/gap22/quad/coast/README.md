# Exterior of an ordinary interval

These additional bounds apply to each rooted class in the [grouped two-overlap calculation](../wake/README.md) and the [split calculation](../spark/README.md). They also apply to the other short-row cases listed below. They use the same upper bound on the progression deficit and the same restrictions on candidate rows.

Suppose the staircase guarantees that an ordinary progression member contains $I=[a,b]$. Let $E$ consist of the board positions outside $I$. Every crooked member uses some position of $E$. For the members missing $c$, remove $c$ from $E$ as well.

## One exterior point

Consider crooked members with just one point $x$ outside $I$. No such member is contained in the ordinary progression member covering $I$, since that would force it to be a progression. Hence its intersection with $I$ is a progression $P$ of at least $K-1$ terms. Use $K=4$ or $5$ in the rooted class as required, and $K=h$ in the class missing $c$. The calculation only uses this argument for $K\ge4$.

Work on a single grid of step $d$ and residue $r$. Any two such traces on this grid meet in at most one term. In fact if they share two or more terms their intersection is a grid segment of step $d$. Together with $x$ it is a progression by hypothesis. Because $x$ lies entirely to one side of the traces, it is the immediate extension of this common segment on that side. One of the two traces has the same endpoint on that side, so adjoining $x$ makes the corresponding member a progression, which is impossible.

Thus count a maximum collection of grid segments with no common edge. The usual greedy algorithm selects a feasible segment with latest starting point and retains only earlier segments ending at or before that starting point. To prove it, replace the last segment in any maximum collection with the chosen one. Its start moves weakly right and it keeps its disjointness from all earlier segments. Repeat in the remaining range. The code scans each grid in decreasing order of starting point. Its quick tests on $P$ and $P+\{x\}$ include the size, omitted root, pivot, progression intersections with fixed steps, nearest terms, unequal gaps covered by an ordinary cell and separate deficits. Every actual candidate passes. The routine solo sums these greedy counts across grids. If it stops early at an independent upper bound on the same class, the resulting number still bounds the class. If its caller is taking the minimum of $b$ and $q+\text{solo}$, it is enough to stop at $b-q$.

## Two or more exterior positions

For a fixed anchor $x$, the rest of its rooted class must hit $E\setminus\{x\}$. Use the first-hit charge averaged over orders on this list. This part is excharge. Add solo if $x$ is exterior. When counting through $c$, the anchor is $c$ itself. Otherwise $c$ is omitted, using the same prices as for the avoiding class.

In vault and vault1, the routine totalU also bounds the whole class missing $c$ when $|E|\le4$. Add one solo bound per possible unique exterior point. For the other members use the first two exterior points $y<x$ in increasing order. If $x$ has zero-based rank $j$, the price $V_{j-1}(x,y)$ accounts for all earlier excluded positions except $y$. This partitions the class by the two first hits.

## Implementations

* coast (SHA1 dee098cfd385c0dfedd0392bd5c8379807c6bcc1) uses the exterior bound for [two-overlap](../wake/README.md). It tries the most recently unresolved step choice first without removing alternatives.
* vault1 (3235ed0ad0257128ccd12f96ec0f6f97dd73fc70) adds totalU to coast.
* vault (a5deee2b0ec146d896ff28a543f00b13f2ec1990) adds both exterior bounds to [three-overlap](../arch/README.md).
* lake4 and join4 apply the first exterior bound with both size thresholds equal to four. See the [short-member refinement](../join4/README.md).

For each directory run Bash on build.sh then use the complete pivot arguments to probe.py. The [combined ledger](../largeledger.py) with --csv identifies the source and receipt for each pivot.
