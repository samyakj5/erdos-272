# A witness shared by all the label classes at an anchor

Use [match241.md](match241.md) and [match243.md](match243.md), including the choice of largest covered square, strip charges and the two-ray clique bounds. [beam245.cpp](beam245.cpp) changes the part for groups with nearest positions p−i,p+j, r<i<Q, s<j<Q. The extra estimate works for the whole range of h in the preceding argument. In [range259.py](range259.py) only k=h=4 is used.

Consider a right private label y in J and fix its opposite anchor c=p−i. All right private labels are in the terminal segment of that anchor. Write M for the upper bound on its degree, b=T+i−M for the minimum possible distance from the anchor to a terminal label and R=T+i−1 for the right arm in coordinates from c. Write l=A−1−i as before. There are at most o true exterior positions.

The rows paying at c,y must all have different j, since a label is private within a group. Their only positive position before the terminal segment is p+j. Indeed a further positive term of their run would force all their projected positive terms onto the run. Any right private term lies in the terminal segment. Therefore a common progression of two such rows containing c and y has step d at least b, dividing y−c. In particular any repeated position w other than c has d dividing |w−c|. These repeated positions are outside the central square.

Define χ by taking the greatest, over 1≤v≤max(l,R)+o, of the number of integers u in [b,R] for which v and u have a common divisor d≥b. When 2b>max(l,R)+o we can take χ=1. A witness missing c of size at most h has at least one term in the central square, since the square contains an actual ordinary interval. Each of its remaining positions can occur twice in at most χ of the label classes. Thus at most (h−1)χ classes have more than h rows.

For a fixed i the bound on the number of available choices j is independent of the terminal position. Put the higher allowances at the first (h−1)χ terminal labels, indexing from the end of the arm inwards. This is a rearrangement of the bound on the sum at the anchor and need not be the true order of class sizes. All other classes can be clipped at h. In the directional downset calculation, count the first h marked cells of row i instead of all marked cells when the current position is clipped. A downset uses an initial segment of the row, so this gives exactly the minimum of h and the number of marked cells used. The separate optimization of the downset for each terminal position remains an upper bound.

For completeness the code permits all but one position to have an avoiding witness of size at most k<h. Apply the preceding bound with k at each i. At the exceptional position replace the two terms of the shortened sum by their larger analogues with h. For maximum possible count V of marked cells in this row and maximum degree M, set q=min(M,(k−1)χ) and t=min(M,(h−1)χ). The difference of the sums is bounded by

    max(0,min(V,h)−k)(M−q) + max(0,V−h)(t−q).

The difference is nondecreasing in the two arguments. One maximum of this correction over both orientations suffices since the left and right anchors are disjoint. In the code the update is skipped unless M>(k−1)χ. The correction is then added once to the label count at each of the two scales.

The independent check [audit245.py](audit245.py) samples boards of sizes 8 through 13, fixes ordinary intervals and short witnesses and enumerates all candidates with crooked projection. It computes an exact maximum compatibility clique for each selected example and compares the unadjusted projection prices, before taking regular credits. Reproduce with

    sh make241.sh
    sh make243.sh
    sh make245.sh
    python3 -IBu audit245.py 10000

The [log](audit245big.log) gives 5658 configurations with 71988 candidates. These comparisons are consistency checks in addition to the proof.
