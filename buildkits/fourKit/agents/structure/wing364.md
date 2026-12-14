# Ideal-specific marks in the size-four search

Use the hypotheses and proof of [wing345](wing345.md) and [wing339](wing339.md). This is the change from versions 342 and 345 to [wing364](wing364.cpp) and [wing365](wing365.cpp) respectively. Build with `sh make364.sh` or `sh make365.sh` and substitute the new version numbers in the run commands for 342 and 345. The shared dependency is [cover364.hpp](cover364.hpp).

For each class of crooked rows through anchors x<y at gap g, take the ideal D of all orders of ray progressions through the anchors appearing in any row in that class. Use the gross allowance called `charge` in [turn358](turn358.md). Its ordinary coverage argument pays the full two for each crooked spanned union. It therefore applies unchanged to twice the number of rows after all those with a single spanned progression have been handled. Write b(D) for this allowance and M(D) for its occupied positions.

As before, two distinct unspanned labels of a row can pay the full two. The residual single-label cases are X=P+v, where P is a progression through x,y of length at least K−1 and v is unspanned. The step d of P divides g. Thus the interior ray of order g/d belongs to D. In the candidate generation of wing345 record each possible label v also in `permit` for this order, separately for K=4 and K=5. For D let V(D) be the union of the lists for the orders in D. This is the additional restriction on all one-label payments.

In the two calculations `mandatory` and `hullmark`, a mandatory subprogression of step d from a single-label row can likewise be tested only against ideals containing g/d. If the single-label case never occurs, use just the maximum no-label premium from the present geometry. This maximum is recomputed before any of the prior-exclusion bounds. All occupancy deductions are as before. In particular no label from M(D) can pay twice.

For `Track.fee` let B be the actual prior excluded positions and O the unspanned obstacles of wing345. Let L be the possible labels after applying its mandatory and reach tests and deleting B. For each ideal whose interior positions are disjoint from B, take the following upper bound on twice the class size.

    n−2 + b(D) − |M(D)∪O| − |B outside O| + |(V(D)∩L) outside M(D)∪O|.

Indeed for the actual ideal, the interior terms and all occupied marks of real charges avoid B. Unspanned positions avoid B and O as well. The extra unit for a single-label case is available only at one of the indicated labels, and each pays at most once by privacy. Adding the fictitious first marks allowed by turn358 can remove at most two units per new occupied position and adds at least two. Thus the bound holds after including them. Maximizing over ideals and rounding down after division by two is valid. The interval range n=22,…,58 gives at most twenty ideals per gap, within the capacity of 24.
