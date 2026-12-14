# Two further step choices with grouped records

Use [the two-overlap checker](../wake/README.md) with the [step-two split](../level/README.md), and likewise step three. This is a separate implementation for $22\le n\le40$. There are no assumptions on which steps occur.

When the staircase has at most seven undecided cells, split by the first present nonordinary progression of step two or by its absence. Within each residue list use decreasing cardinality with deterministic ties. Let $b$ be the former capacity minus the remaining suffix length, using zero remaining terms if absent. Replace $N$ and the upper bound on $D$ by their values minus $b$. This is charged to A in the final arithmetic only, leaving ordinary cells unchanged. Test the panel afresh with this information. If further refinement is needed, repeat for step three, requiring the two selected progressions to intersect whenever both exist. These alternatives are exhaustive. A failure of this test still allows the ordinary panel to split.

The selected progressions impose several necessary conditions.

* Every listed candidate member must meet each selected progression in a nonempty progression. One can omit that test for an upper bound. The code carries it out on four-members, singleton records and the exceptional shapes. For the remaining partners of a size-$h$ member, it requires the existence of a possible hit with each selected progression.
* At a selected step the nonordinary loss in a proposed member's debt is the suffix length minus the number of compatible cells in that suffix. If the step is absent, this contribution is zero. The receipt of a proposed member stores the unrestricted losses and compatibility masks on both steps, plus the unrestricted total on later steps. Requiring the original unrestricted loss to be no greater than the adjusted budget plus the two already charged amounts is still valid. The sum of those charges and the adjusted loss always dominates the unrestricted loss. The code uses that weaker test to filter groups before checking the adjusted loss for surviving records individually.
* As in the step-two note, remove all newly protected pairs from the free count and add the occupied positions on either fixed progression to mandatory. Remove any pair only once, testing ordinary coverage then step two before deducting a protection supplied by step three.
* As in the overlap note, unselected steps retain their former registration restrictions. A selected step only registers additional pairs against possible members on the surviving suffix through $c$. Its other residues are now excluded, and no already protected pair may be registered as free.

The compatibility masks fit two 64-bit words per step-two residue and one per step-three residue. A residue contains at most 20 or 14 board positions respectively, so at most 110 or 56 possible intervals span the pivot. Four-member receipts use indices below $52^3$, and grouped records use $170000+52q+z$ for core number $q$ and position $z$. The bounds in the grouped candidate note give indices below 800000. Each new board increments the receipt generation before use.

## Replay

Use stairs.cpp with SHA1 f90c052b3087c072d7ab04429653cdbc6da277ac. The trial.log file includes the eight previously open pivots at $n=30,h=5$. Each FIXED entry is a fresh proof of the whole indicated pivot. The board driver and full-run syntax are unchanged.

    bash build.sh
    python3 -IBu probe.py 30:5:0:12 30:5:0:13 30:5:0:14 30:5:0:15 30:5:1:13 30:5:1:14 30:5:1:15 30:5:1:16
    python3 -IBu check.py 24:5
