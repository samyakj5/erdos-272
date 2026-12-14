# Reserve one step-two member

This extends [the staircase estimate](../floor/README.md) for the second minimum four with a shorter member. Use all definitions, bounds and caveats there. Only the final test before splitting a small unresolved staircase changes. The implementation requires no more than 63 candidates of step two on either residue. A larger case triggers an error.

Within a fixed residue, order all step-two candidates of size at least four by decreasing size, breaking ties deterministically. Split on the residue and the first of these candidates actually present, or on none present. These are exhaustive, since distinct residues are disjoint. Let $g$ be the largest original number of candidates in either residue and $g'$ the number from the chosen candidate onwards in its residue, or zero for no step-two member. Put $b=g-g'$. Replace $N$ by $N-b$ and the deficit budget by the former budget minus $b$. The code effects the change by subtracting $b$ from the addend $A$ in the final comparison while leaving the original ordinary panel unchanged. A case with $b$ exceeding the previous budget is impossible.

In a nonempty branch the chosen progression $G$ gives three extra conditions.

* A proposed triple, four-member or singleton record must meet $G$ in a nonempty progression. Recount its step-two debt using just the $g'$ surviving candidates, counting absent candidates among these, with the other steps unchanged. In an empty branch the new step-two debt is zero.
* In inside for $x\in G$, discard any free pair $y,z$ in $G$. These three points are spanned in every rooted crooked row containing them, by intersection with $G$. The code tests whether an ordinary member already discarded them to avoid a duplicate deduction.
* In mandatory for two anchors in $G$, include the remaining positions of $G$ among the initially occupied positions. Again this does not subtract the first-hit exclusions from the same estimate.

In each case, start afresh with eval and tighten prices and budgets. The node clears only if every case succeeds. Otherwise restore the unconditioned state and split the staircase. A surviving exact staircase fails. Input and build conventions are unchanged from the base version. The files n22h5.log and n22h6.log are local runs.

    bash build.sh
    python3 -IB check.py 22:5 22:6
