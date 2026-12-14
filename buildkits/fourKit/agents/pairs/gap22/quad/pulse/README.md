# Mandatory hits and faster coverage

This directory uses [the two-overlap estimate](../ascent/README.md) with two refinements to the staircase recursion. Use stairs.cpp with SHA1 ed29aed361069fa1c91ea5f931c3e1aece3b9b18.

First, [force all cells](../drift/README.md) having more possible supersets than the current bound on the deficit. Also reject a covered cell with no possible superset.

Second, any proposed member must hit an actual ordinary member covering each guaranteed covered cell. For each start $i$ with $r(i)\ge p$, the cell $[i,r(i)]$ is covered. Suppose the proposal has nearest positions $u\le p\le v$ and omits $p$. Write $Q(a,b)$ for the number of possible ordinary cells containing $[a,b]$. If $Q(i,v)=0$, no possible ordinary member containing $[i,r(i)]$ can reach $v$. The covering member must therefore reach $u$. It follows that $Q(u,r(i))>0$. For fixed $v$ check the largest such $r(i)$, which is enough by monotonicity. These tests are stored in needs and used for proposed four-members, singleton records and the smallest member missing the root. A proposal containing $p$ already hits all relevant cells.

The remaining changes select a different cell order and allow the step-two split earlier. These are choices of search order. Each deduction still requires either both sides of the coverage split, all possible step cases, or a direct upper bound.

Build as before with Bash and g++. The optional arguments $i,j$ in n:h:i:j select center residue $i$ modulo $j$ within the reflected half-board. A run ending in FAIL lists at most eight OPEN pivot cases. [The repair checker](../trip/README.md) replays full failed pivots. In a shard with more failures than listed cases the complete shard is replayed.
