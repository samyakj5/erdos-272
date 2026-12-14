# Joint deficit of four witnesses

Use the [third-hit estimate](../trip/README.md) on the full pivot named by each argument. This adds two further tests in trim after both step-two and step-three choices are fixed. Use the version of stairs.cpp with SHA1 4f641515f80fab31a8def9669499a7fc17686aab. The older run in the adjacent harbor directory is invalid and should be ignored.

Use the notation of [the overlap note](../ascent/README.md). At this point A and N have been adjusted to account for earlier nonordinary losses. The counterexample condition is
$$R+U-D+A+N-B\ge1.$$
The four actual members under consideration are Y, Z, T and a size-h member H avoiding the root c. Only the first three are required for the first test. Calculate a lower bound on D caused by their simultaneous presence.

* For a member W let its terms nearest p be i(W) on the left and j(W) on the right, both allowed to equal p. The still possible ordinary cells missing W are those with start greater than i and end less than j. Intersections of several such rectangles use the maximum i and minimum j. Count their union by inclusion-exclusion, restricted to still possible cells throughout. Joint uses the seven terms for Y,Z,T and extraUnion adds the eight terms involving H.
* At steps two and three take the remaining list on the selected residue, restricted to cells compatible with every proposed member. The drop in the count is a loss. The masks are obtained by intersecting the individual compatibility masks. An empty list is used for a step known absent.
* At every higher step, the loss is its original capacity minus the maximum number of cells compatible with all proposed members on any single residue. The arrays of masks in later and lateLoss and the final loop of enough compute this by intersections. Empty steps contribute zero.

These losses are additive because they concern disjoint classes of progressions. The first test uses the joint loss of Y,Z,T as a lower bound on D, along with the separate lower bounds on D from each individual member. The upper bound on U for any fixed triple of witnesses is the sum of the through-x and avoiding-x bounds from the third-hit estimate. The grid maximum before choosing T uses Y,Z alone. For each T start a fresh refGrid using this maximum and reduce it by the third-hit bounds for this T only.

The second test uses every possible H on the precomputed outside list. The list is used only on boards up to 25 with h at most six. If unavailable, including a zero-length list, the code skips this test. Retain every H passing the individual feasibility tests with the saved deficit allowance, then require nonempty progression intersections with each of Y,Z,T. Let r(H) be the smaller of the current upper bound on R and its first-hit bound with the h specific partners of H. Let d be the joint deficit above for all four members. Necessarily
$$r(H)-d\ge B-A-N-\text{upper}(U)+1.$$
Test this also with any partial sum of the nonnegative losses or with any individual debt in place of d for early rejection. A triple Y,Z,T is eliminated only if every possible H is rejected. Thus any previously successful test remains valid even if this additional test is disabled.

## Replay

    bash build.sh
    python3 -IBu probe.py 22:5:6:11 22:5:6:12 22:5:8:8 22:5:8:9

FIXED is printed only for a complete successful pivot. The code uses 64-bit masks for the indexed candidate sets. The driver limits the board to 30 and the preparatory check rejects step-two or step-three lists of more than 63. On each residue of any later step there are at most eight board positions and at most 15 intervals of length four or more. Each row list through the root and a fixed other point has at most 378 entries.
