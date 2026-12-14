# The minimum-five case through 24

Let 18≤n≤24 and let all members be distinct subsets of {0,…,n−1} of size at least five, with every intersection of distinct members a nonempty arithmetic progression. Then the family has at most B(n)=binom(n,2)+ceil(n/4) members. This statement has no assumption on avoiding sizes, common positions or short-member branches.

Run from agents/algebra/check42 with Python 3 and a C++17 compiler. On the Mac the loader uses the installed Homebrew LLVM. On Linux it uses the built shared object.

    python3 -IB arched7.py
    bash makearched.sh
    python3 -IB arched.py 18 19 20 21 22 23 24

The sources are [arched7.py](arched7.py), [arched.cpp](arched.cpp), [makearched.sh](makearched.sh) and [arched.py](arched.py). The two checks give [the individual log](arched7.log) and [the clique log](arched.log). The last command raises an error if any check fails or any search limit is exceeded.

## Private triples

An increasing triple a,b,c is spanned by a set X containing it if X contains the progression from a to c of step gcd(b−a,c−a). Every progression containing the triple contains this progression. Thus every unspanned triple in a member X belongs to no other member. It cannot itself be a progression triple. There are N(n)=binom(n,3)−floor((n−1)²/4) triples on the board that are not progression triples. A set is crooked if it is not a progression. Such a set contains three successive terms with unequal successive gaps, so it has a positive count v(X) of unspanned triples.

In a crooked set of size at least seven some block of seven successive terms contains such a triple. All unspanned triples in the block remain unspanned in the set since terms outside the block are outside its hull. Translate the block to start at zero. The first check enumerates the remaining six positions in {1,…,23} and tests all 35 triples in every crooked case. The minimum count is 11. Thus all crooked sets with v(X)<8 occur at size five or six.

All integer hulls of the members have a common position p, since the largest left endpoint is no larger than the smallest right endpoint by intersection. Reflect so that p≤floor((n−1)/2). Assign weight 8−v(X) to each crooked five- or six-set spanning p with v(X)<8. Call these the candidates. Join two distinct candidates if their intersection is a nonempty progression. The occurring candidates constitute a clique K, of total weight W(K).

## The progression deduction

For a clique S⊆K, allow as regular members only progressions of length at least five spanning p and intersecting every element of S in a nonempty progression. At each step d there is at most one residue in use. The residues all agree with some R modulo their respective steps, since pairwise intersection gives agreement modulo each pairwise gcd. For these boards the steps are at most five. Choose R modulo six, either lift of its parity modulo four, and any residue modulo five, also allowing arbitrary choices for unused steps.

For step d let B_d count nonprogression triples contained in at least one actual regular member of that step. On its residue grid the covered index intervals [x,y], x<y, form a downward closed family under passage to subintervals. Here covered means contained in at least one such member. Each covered interval contributes H(y−x+1) to B_d, where H(i)=i−2−(i mod 2), counting triples with these endpoints and excluding the midpoint. Use B_1,B_2,B_3,B_5 for deductions. At step four only count regular members. The pairwise overlaps among the prime-step deductions cost at most

    O = sum N(ceil(n/(uv)))

over prime pairs u<v in {2,3,5,7}. A common triple lies in the same residue modulo uv. The terms involving seven are zero.

For an ordinary covered interval with endpoints x,y, write Δ=y−x. Subtract H(Δ/2+1) from its deduction when both endpoints are congruent to R modulo two. Subtract H(Δ/3+1) under the corresponding test modulo three. Add H(Δ/6+1) when both tests hold. These adjustments discard every possible overlap with steps two and three. A possible overlap with step five has endpoints at distance 5j, in the same residue modulo five, with j=3 or 4, since j≤2 allows no nonprogression triple. There are at most two such triples per endpoint pair. Move both endpoints inward independently by 0,…,4. The resulting 25 ordinary covered intervals are disjoint as lists of cells for distinct original endpoint pairs on this residue. Their total H is at least 238, as one sees by summing H(5j−i−k+1) over 0≤i,k≤4. Therefore the additional overlap costs at most floor(B_1/100). Keep 99 percent of the original ordinary deduction, then perform the adjustments just specified.

Define V(S) to upper bound five times the difference between eight times the number of actual regular members and the size of the union of their covered nonprogression triples, less 5O. It is computed by maximizing on each grid the revenue of 8 per allowed covered regular cell minus the deductions above, including all covered cells in those deductions even when the cell is too short to be a member. Work at scale 5 on the nonordinary grids and 100 on the ordinary grid. On the ordinary grid divide its optimized contribution by 20 and round down. This remains valid since using the exact floor(B_1/100) gave an integer in scale 5. Sum the compatible grid maxima and take the best over residues.

For the optimization, the last covered right endpoint in each row x is y_x, set to x if no interval in that row is covered. Downward closure gives y_x≤y_(x+1). Starting at the last row, take each possible y_x and add the row sum through y_x to the suffix maximum for the next row at endpoints ≥max(x+1,y_x). This gives the arrays in value. The first grid is always the ordinary grid. Every enlargement of S only removes allowed regular cells, hence cannot increase V.

Private triples are disjoint from regular coverage. Therefore a counterexample would require, for every S⊆K,

    5 W(K) + V(S) ≥ 5 (8(B(n)+1)−N(n)−O).

## Clique check

The function init enumerates five- and six-bit masks in increasing order and computes the candidates and their compatibility graph directly. The function walk keeps the chosen clique S, the remaining possible vertices and the corresponding allowed regular cells. A greedy coloring repeatedly extracts a mutually nonadjacent class by taking vertices in decreasing weight order and removing neighbors from that class. A clique uses at most the first weight of each class. If this bound added to W(S) fails the necessary inequality, the branch closes.

At the first one or two levels order the remaining vertices by the new required weight after selecting that vertex. Try each possible first selected vertex, excluding earlier ones. The total color bound before the selection is still valid after selection. At later levels branch in reverse coloring order. The remaining prefix is bounded by the sum of first weights through its last color, even if only part of that color is left. Check the necessary inequality with the current regular allowance and then with the smaller allowance after selecting the next vertex. Each recursive call retains only allowed neighbors of the selected vertex. Stopping with S itself is tested at every visited node. A potential counterexample, any capacity overflow or an exceeded visit cap returns failure. The logs include n, p, success flag, candidate count, initial required weight in fifths, visit count and the nonzero depth counts. The search uses integer arithmetic throughout. There are at most 4096 candidates of weight at most seven, at most 1200 grid cells and at most 100 grids. All masks use unsigned 64-bit words. No bit of a board exceeds position 23, and the next bit in the progression test is at most 46.
