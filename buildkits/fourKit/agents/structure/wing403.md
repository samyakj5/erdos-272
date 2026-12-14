# All first-hit orders on a four-member

Use [wing398](wing398.md) and [wing401](wing401.md). This version is used in the first branch with h=k=4 over n=26,…,29. Keep the same schedules and scopes as version 401. Replace 401 by 403 in the commands and files, and use the same [cover393.hpp](cover393.hpp).

The pair and multiple-triple cases are initially tested with unrestricted prices. The refinement here concerns the later charges for measured crooked rows that have at least four elements. Suppose that the measured rows through x hit a particular four-member W avoiding x. For y in W and E⊆W minus y, let f(x,y,E) be the upper bound on those containing y and avoiding E. Use the minimum of the following charges.

* Use the basic cap and the earlier doubled bound reduced by |E| before halving.
* Use the minimum-length charge of wing398, testing all necessary positions of the exceptional configuration against E.
* Use the marks available after removing E, as in [wing364](wing364.md).
* When the improvement at length five used only one bad point and that point belongs to E, use the length-five bound as explained in [wing328](wing328.md).

This is timed in [wing403.cpp](wing403.cpp). All partners are distinct from the root and the omitted points. The order-independent prices of wing401 remain sufficient at other calls.

The charge after one specified position b of W is already excluded can be computed by a short recurrence. Given the first two exclusions s,t and the remaining two hits i,j of W, the cost at that stage is at most

    min(f(x,i,{s,t})+f(x,j,{s,t,i}), f(x,j,{s,t})+f(x,i,{s,t,j})).

Minimize the cost after one exclusion s by adding f(x,t,{s}) to the preceding formula and varying t. These are the four entries in afterfirst indexed by the position of s in increasing order in W. Finally minimize the unrestricted cost by adding the basic pair cap through x,s and varying s. This is leastsum. Each of the twenty-four orders bounds the measured rows by partitioning them at their first hit. The minima can be used in the upper bounds for stars and partial-witness charges, and in the sorted tables of wing401. For the partial witness W=b+R use the entry for first exclusion b to count through a off b. The raw components are at most 4(n−2) and all three-part suffix charges fit into a signed byte.

## Version 404

The same commands with 404 instead of 403 use [wing404.cpp](wing404.cpp). An additional bound is used in the partial case W₁=P+D, W₂=P+E, T=b+R. Here P={a,b}, E is a pair and D is a disjoint pair or a singleton. R is disjoint from P but need not be disjoint from D or E.

For a choice x in D and y in E, place x last in D and y last in E. Charge all rows missing P by the two first hits in these lists. Use timed on all classes other than the last-last class, with P and the earlier points excluded. Their sum is rest. In the last-last class the excluded set is

    B = P ∪ (D minus x) ∪ (E minus y).

If x or y belongs to R, skip this refinement. Otherwise every row here hits R outside B. For a repeated hit t in that list, every row through t contains the minimal progression H(x,y,t) by taking its intersection with another such row. This progression must be disjoint from B. The precomputed masks travel test this condition exactly by taking the integer gcd.

If no t passes, the class size is at most |R outside B|. If exactly one t passes, remove every row with a private list hit. These deletions can be charged to distinct list positions absent from the remaining rows. If a row remains it contains H(x,y,t), because each list hit in it recurred in the original class. As in [wing311](wing311.md), apply the common-progression bound to the remaining rows after the chosen private positions have also been deleted from the board. This gives an upper bound on the original class of

    max(|R outside B|, n−|B∪H(x,y,t)|).

The empty remainder is covered by the first term. If several t pass keep the previous estimate. Adding rest and minimizing over x,y yields an alternative charge for the rows missing P. In particular replacing the former off-P upper bound by this one leaves all charges on P and the single global regular-loss deduction valid. The first comparison of the ordered list of partial witnesses still uses the original, weaker threshold so that early termination remains valid.
