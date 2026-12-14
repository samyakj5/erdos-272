# Root and gap counts for the four-point cases

This is a reading guide to [balcony.md](balcony.md). The argument extends the ordinary-interval bound of [cloud56.md](../../independent/next279/fjord/algebra/cloud56.md). It does not change the underlying split into witness sizes or the target inequation.

## Reduction to a short list of roots and a downset

Ordinary regular members are intervals with common pivot p. Their union J has arms A,T including p, with o positions outside. A pair across p with distances i,j is covered if some actual ordinary interval contains both points. The z uncovered cells form an increasing set. Another e cells are covered but absent as actual intervals.

Fix Q so the square of distances below Q is covered, with Q²>e. If Q is the full guaranteed width use no forced corner. Otherwise (Q,Q) is uncovered, forcing U=(A−Q)(T−Q) uncovered cells. For a crooked member avoiding p let i,j be its nearest distances from p on the two sides, truncated at Q. The initial i by j rectangle of intervals misses this member, hence all those cells are absent.

Take r to be the largest i with j=Q, and s to be the largest j with i=Q, allowing zero when no such row exists. The r+s positions in these initial strips together with p are the selected roots. Pay a member meeting this list through its first root. For the remaining members the possible pairs (i,j) lie in a downset in shifted positive coordinates, of area at most

    H=e−(r+s)Q+rs.

The scripts enumerate these widths and the allowed arm lengths. A separate extension sometimes increases one cutoff at small additional cost.

## Three sources of savings

**Private pairs at a root.** Translate a fixed root c to zero. A pair in the row is unspanned when no progression inside it goes through both points and zero. Such a pair is private among all members through the root by the intersection hypothesis. There is at least one in each crooked row. The exceptions to having two or three are classified in [onepair.md](onepair.md). Within the interval where all points are covered with c, interior unspanned pairs must be uncovered. Farther positions are charged separately. Using two, three or four units per row leads to complementary estimates. In the four-unit version, a repeated exterior support forces other short rows to meet it because the private petals are disjoint. This restricts how many different roots can all receive their worst price at once.

**Gaps and private positions.** At an unrooted nearest pair, the two anchors are consecutive. Each label outside the consecutive progression section is private within that group. Interior private labels on either side are confined to the corresponding uncovered terminal positions. The sums of the terminal degrees satisfy an overall budget z−U minus the degrees already charged at strip roots. Decompose the degrees into terminal layers and bound how many groups can occur in each layer. Groups at a common gap have disjoint section residues, limiting the number of rows with only one private label. The gap count and layer count can be combined with the root estimates because they share the same degree correction.

**Actual regular progressions.** At grid step d let Δ_d be the difference between the ordinary intersecting-interval maximum on its longest residue grid and the actual number at the measured lengths. It is unused regular allowance. Endpoint pairs of actual grid intervals crossing the strip cannot be unspanned at a root lying in the same grid. The protected-pair calculation charges at most the chosen number of units per interval, so within the same number of units per row the loss from absent intervals is absorbed by Δ_d.

There is a second use of the allowance. If no actual length-eligible grid interval lies wholly in the central square then Δ_d is large, by optimizing the common grid pivot explicitly. Otherwise every remaining member must meet such an interval in its consecutive progression section, since its private labels are outside the square. Enumerate the active residues for d=2,3 and optionally 5. A small integer recurrence finds the largest possible number of permitted positions in the nearest-pair downset. The same filter bounds each terminal layer. The absent-grid alternative is evaluated separately, avoiding repeated use of the same Δ_d.

## Source guide

* [balcony91.py](balcony91.py) applies the strict k=h=4 budget, including the branches measuring members from size five. Its successor [balcony92.py](balcony92.py) adds the common-interval four-unit estimate.
* [balcony107.py](balcony107.py) includes the stronger protected charges and the active-grid projection. [balcony109.py](balcony109.py) and [balcony110.py](balcony110.py) strengthen the short-support classes and expand the range of roots where the estimate is tried.
* [balcony111.py](balcony111.py) refines three-unit estimates at size at least five. [railing103.py](railing103.py) and [railing108.py](railing108.py) are separate wrappers for h>4 in the size-five and size-four branches. [railing106.py](railing106.py) is the size-at-least-six version.
* [balcony.md](balcony.md) gives the proofs and replay conventions. The numerical method uses integer arithmetic. The compiled routines are optional. The per-instance logs determine which drivers actually completed a case.
* [balcony116.py](balcony116.py) uses the same short central progressions to restrict both nearest groups and supports at selected roots. [balcony117.py](balcony117.py) additionally enumerates all size-five-or-larger shapes with at most three unspanned pairs. It groups the most frequent shape type by its unique label and bounds simultaneous multiplicities via disjoint petals.
* [balcony120.py](balcony120.py) includes the reserve argument of [four120.md](four120.md). [balcony128.py](balcony128.py) chooses the ordinary pivot nearest the union midpoint, giving compulsory endpoint restrictions on every regular step.
* [balcony142.py](balcony142.py) uses an odd-step count for interior pairs when a measured step-two progression is present in a central window. The nearest groups now have separate degree budgets on the two sides. [balcony144.py](balcony144.py) allows nine selected roots.
* [balcony149a.py](balcony149a.py) subtracts missing regular progressions forced by the two strip witnesses, and combines these deductions with protected pairs. [balcony151.py](balcony151.py) bounds exterior support multiplicities by using a common small avoider at each root.
* The complete search can leave isolated cells for a second pass. For n=61 the first [log](sweep123-61-41.log) exhausted its queue, and [the second](cover144-61-41.log) checked all 15 remaining cells.
