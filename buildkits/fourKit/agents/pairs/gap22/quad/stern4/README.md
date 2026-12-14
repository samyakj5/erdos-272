# Private labels with missing core points and minimum five

Use [the optimized first-hit proof](../keel4/README.md) for the partial overlap of four-members on $22\le n\le32$.

## Feasible one-label records

In the [two-anchor estimate](../../../../../independent/lockcover.md) each nonexceptional crooked member with exactly one private label has the form $P+\{v\}$, with $P$ a progression through the anchors. From the earlier tests we have lists of candidate cores and of possible labels at each core. For any slot with earlier labels $J$ absent, discard a label if every candidate core supporting that label meets $J$. In the threshold-five case discard supports with fewer than four terms as well. This is omitSupport. It only reduces the list for the charge for one-label records. In the clipped upper bound, the separate count of records whose extra label is spanned uses the unfiltered upper bound with the appropriate minimum length. All estimates for the restricted list continue to use the full occupied mask of the original calculation.

## Minimum five in the class $X$

When no four-member through $x$ misses $c$, every member of $X$ has size at least five. Apply the full two-anchor count in each first-hit slot on $T-\{c\}$ with this threshold. In particular the labels and possible spanned extra records come only from cores of size at least four. In fifthBill one can use the minimum of three upper bounds.

* The old price, including the [minimum-size bound at five](../../paircost/README.md).
* The occupied-label bound at threshold five with $c$ and the earlier labels in the occupied mask.
* The clipped bound at five with $c$ and the earlier labels deleted from the board.

For an order of $T-\{c\}$, add the three prices and minimize over the six orders. For the quick pass one may instead average the three rank prices for each hit and maximize the resulting value over possible $T$. A rank price can also be bounded by the price with no earlier exclusions.

If $|x-p|<|c-p|$, the minimum-five alternative is forced by the choice of $c$. In this case the quick price is already available when choosing $Y,Z$. All regular four-members through $x$ missing $c$ are absent. Their cost, computed by barring, is used as in the partial-overlap note. When the registered bound on $R$ alone is used, those absent ordinary intervals cannot have been charged to the registration since they miss $c$. They can still contribute to the simultaneous deficit by maximum with the other required costs. The bound for registered prices on all three classes only subtracts the ordinary omissions for $Y,Z$ and nonordinary omissions as in the original grouped test.

## Replaying

The SHA1 of stairs.cpp is 46585c717c73722b6785c9d77bc1b1337f566a00. A successful individual pivot prints FIXED and status 1.

    bash build.sh
    python3 -IBu probe.py 30:4:14:15 31:4:15:15 32:4:15:16
