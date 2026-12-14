# Grouped choices and registered ordinary intervals

Use [the partial-overlap argument](../spur4/README.md) and [the occupied-label registration lemma](../registration.md). The following additional necessary tests are used in this checker. All hats on deficit bounds are conditional on a counterexample. In particular, after eliminating an impossible group of short witnesses we may continue to reduce raw bounds by maximizing only over surviving witnesses.

## Consecutive choices of the first present progression

For each step $d=2,3$ use the order and first-present split of [the step checker](../spark/README.md). A group with some progression present specifies a residue and a nonempty block of possible first indices $i,\ldots,j-1$. Absence of all progressions at this step is a separate option. The group has these necessary properties.

* All present progressions are in the suffix beginning at $i$. Charge the excess of the capacity over the length of that suffix to the deficit and subtract it from the remaining allowance. This is exact for a single first index, and still gives a valid charge for a block of indices. Restrict the block further whenever the charge of a later first index would already exhaust the budget for a counterexample.
* Each candidate member must have nonempty progression intersection with at least one progression of the block. For a list of simultaneous candidates one may require a single first index compatible with all of them. The functions joint, viable and meets test these properties. A negative joint test used as the numeric cost $n^2$ cannot be offset by the subsequent addition of the nonnegative joint loss for steps at least four, as explained below. Two groups at different steps must have intersecting unions.
* The intersection of all first choices in a block, called span, is certainly contained in a present progression and thus provides mandatory coverage. In a two-group test avoid duplicate coverage between the two intersections. The union called chosen only tests possible support, apart from barring where a four-element union forces the first choice to be exactly that union.
* The suffix allowance minus the number of suffix progressions compatible with candidate members gives a lower bound on the remaining deficit. Candidate progressions at later steps can also be restricted to those meeting some first choice of each group. In common and follow the test common includes the larger individual loss for steps at least four. The joint loss for those steps is at least that large. If common returns the impossible cost from a failed joint test, the two-witness scan rejects this immediately.

A node with a fixed ordinary panel can therefore test entire blocks. When necessary the code bisects a block and tests both halves. The reported upper bound on the deficit before bisection applies to both halves after restoring the group charge to account for any change of suffix. If step three fails for a block at step two the checker can bisect the latter block as well. The first index that failed at an earlier node is tested first for speed. All remaining indices in its residue are still tested on one or the other side of it. A failed preliminary test with the ordinary panel undecided allows a further split of that panel. At an exact panel any unproved alternative prevents a successful receipt.

## Conditional coverage and witness refinement

At every stage the minimum later-step charge from the selected groups is fixture.toll. If the number of ordinary cells in the panel covering a pair exceeds budget minus that charge, the pair is necessarily covered by an actual interval. This follows by adding the ordinary and nonordinary deficits. The matrices right and left gain these mandatory coverages before computing the pair prices. The ordinary panel counts themselves are unchanged.

The registered bounds on $R$ can be decreased by the ordinary missed rectangles of $Y,Z,T,H$ because every charged interval contains $c$ and a hit of $H$. In particular the list of $H$ is sorted by this decreased bound. The registered bounds for all three classes together can be decreased by the missed rectangles of $Y,Z$ only. In both cases the full nonordinary losses can still be charged. The raw bound used for further deficit limits uses the original prices. For fixed $x$ and a proposed $T$, when $H$ contains $x$ it must also contain at least one of the three elements of $T$ different from $c$. Iterate the lists indexed by the three corresponding pairs, skipping repeats. The alternative with no such $H$ retains the previous search by pairs of petals.

## Replay

The SHA1 of stairs.cpp is 510926b784a5fb7a93faedd7259d7c7f34762b49. A successful individual job prints FIXED and status 1.

    bash build.sh
    python3 -IBu probe.py 25:4:12:12
