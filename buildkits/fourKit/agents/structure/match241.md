# Doubling matchings and terminal classes

This estimate concerns arbitrary measured length L≥4, with each position missed by some member of size at most h. No gap between the largest and second largest minimum avoiding sizes is assumed. It applies when the union J of the ordinary intervals is the board. The functions [match241.py](match241.py), [beam241.cpp](beam241.cpp) and [pier241.cpp](pier241.cpp) implement the argument for 21≤n≤69, 4≤L≤8, 3≤h≤10. Their precondition for the measured ordinary count is length **three**. For nonordinary regular members and crooked rows the measured length is L. Shorter members may still serve as witnesses.

Let p be a common point of the ordinary intervals with arms A,T including p. A cell (a,b) stands for the potential ordinary interval [p−a,p+b]. A cell is covered if an actual ordinary interval contains it. The uncovered cells are an upper set of size z. There are e further missing cells in the covered part, so the ordinary count is AT−z−e. Upper bounds on z,e can be used in the estimates. Let Q be the largest side of a covered square from the origin. The uncovered set contains the entire corner [Q,A) by [Q,T), of area U. There are at most D=z−U further uncovered cells. We require Q²>e so that there is an actual ordinary interval contained in the square.

## Strips and roots

For a measured crooked row avoiding p, truncate to Q the distances i,j to its nearest terms on the left and right, giving a missing side the value Q. The rectangle [0,i) by [0,j) is covered and absent. The case i=j=Q is impossible. Let r be the greatest i attained with j=Q, and s the greatest j attained with i=Q, using zero if no such row exists. These strips together force Q(r+s)−rs absences. Put H=e−Q(r+s)+rs. We use the argument when r,s<Q−1.

Select p and the r left and s right positions nearest p. Assign each row hitting any of these roots to the first root hit, in order of increasing distance, left first at a tie. The sets remaining concern the nearest groups r<i<Q and s<j<Q. The downwards closure of their anchor pairs has area at most H, since its translated cells (i−1,j−1) are covered and absent outside both strips.

Fix a left root c=p−i at displacement i≥0, treating the pivot this way. For a right root reflect the argument and the order at ties. Center coordinates on c. Put

    l=A−1−i,     R=T−1+i,     Mᵢ=min(T−Q, floor(z/(A−i)), floor(D/(Q−i))) for i>0.

Let uᵢ be its uncovered degree to the right. Then u₀=0 and uᵢ≤Mᵢ by the uncovered rectangles. The effective positions are −l through R−uᵢ. The uᵢ larger positive positions are called terminal. The earlier roots are exactly the first b positive positions when b roots preceded c.

The negative terms constitute a ray of consecutive multiples back from zero, by an ordinary interval reaching the left end of the board. All positive terms are past p and together form a progression, by an ordinary interval reaching the right end. The effective positive terms form a ray of multiples from zero by an interval joining c to the last effective position. At least one positive term must occur. Let f be the nearest positive distance.

When i>0,

    min(f−i,T−uᵢ) ≤ Q+floor(H/i).

Indeed the i left distances 0,...,i−1 miss the row, and each cell there with right distance at least Q but below min(f−i,T−uᵢ) is covered and absent, outside the reserved strips. See also [corner170.md](corner170.md). In particular if f is effective use f≤Q+i+floor(H/i). If T−Q>Mᵢ+floor(H/i), the same restriction holds even without assuming effectiveness.

As in [pier225.md](pier225.md), a mode may specify central masks from actual regular members inside [p−Q+1,p+Q−1] or their absence for selected steps. We write coordinates for these masks as p−x.

## Two-ray rows

Suppose there is just one positive term or the second is 2f. The whole positive part is then an f-ray. There is a negative ray with first distance x≠f. The nearest triple −x,0,f has unequal consecutive gaps. Thus its opposite endpoints form an uncovered pair and no other row at this root can use the same pair. We require

    floor(l/x)+floor(R/f) ≥ L−1.

At least one endpoint is outside the central square. If both are outside, test that the root itself meets every prescribed central mask. Count these corner choices once. If only one endpoint is outside, fix that endpoint and orient it on the right, allowing the root to be on either side of p. The other endpoint must be strictly to the left of the root and cannot be an earlier selected root. The central terms are contained in the ray from the root through that other endpoint. Test all required masks on this ray. Also impose the preceding rectangle restriction on the far endpoint whenever it applies.

Here is the matching improvement. Whenever 2f>R for the endpoint on the right, the left ray must contain −2x and in fact must reach −(L−2)x. No two available distances x and 2x can both be used with the fixed f. Otherwise the intersection contains −2x,0,f consecutively, forcing 2x=f, forbidden for the row having first distance 2x. Among the eligible distances the conflict graph is a disjoint union of paths. Process the distances from greatest to least, keeping any distance whose double has not been kept. This is optimal on every suffix of the available positions. Indeed the greatest vertex has at most one smaller neighbor, so it can replace that neighbor in an optimum or be added if neither was present. After removing both positions the same argument continues.

## Rows with a break on the positive side

In all other rows the second positive term y is distinct from 2f and is terminal. If at least two terminal terms are present, select the first two terminal terms. Their pair is private through the root. If f itself is terminal, these two positions are f,y and form unequal consecutive gaps with zero. Otherwise they are y and its successor. An intersection containing zero and both would have to take either no intervening positive point or just f. Taking f would force y=2f. Omitting f would force the successor to equal 2y, whereas the positive progression gives 2y−f. Thus all these rows cost at most binom(uᵢ,2).

The remaining rows have exactly two positive terms f,y with f effective and y terminal. For fixed c,y call their number m(c,y). Here y is measured from c. The values f are distinct by the private triple 0,f,y. There is a negative ray because L≥4. For the terminal at position p+T−j with 1≤j≤uᵢ, count possible f with

    b < f < T+i−j,     f≤Q+i+floor(H/i).

When f<Q+i, the positive point lies in the central window. Any central negative terms must be on the f-ray by the ordinary interval covering the square. Thus test every mask on the negative f-ray together with zero and f. For f≥Q+i allow every f without this test. The resulting bounds Kⱼ are nonincreasing in j.

Call the root eligible for the following further bounds when 2(T+i−Mᵢ)>l. For any terminal y, two rows of its class share no positive term other than y. Their common progression through zero has step y. Thus the sets left on deleting the positions

    c, c+y, c−y

are pairwise disjoint within the class. An off-board position is simply ignored. For L≥5 the negative first distance x satisfies (L−3)x≤l, hence x<y. These first distances must then be distinct. We may clip Kⱼ at floor(l/(L−3)) for L≥5.

Choose a witness of size at most h avoiding c. Each class with m(c,y)>h forces that witness to contain c+y or c−y by disjointness. These pairs are disjoint over y and entirely outside the central window. The witness also meets an actual ordinary interval inside the window. Hence at most h−1 classes at this root can have more than h rows.

## The first large class on one side

Use threshold t=8. Consider the first eligible root on this side with at least one class of size at least t. This choice and the number a of such classes there are enumerated, including the possibility that there is no such root. If h<t then a≤h−1. At all earlier eligible roots all classes have size at most t−1. At the chosen root the same cap holds after its first a classes when sorted by decreasing size.

At a later eligible root c′=p−i′ consider a class with positive terminal position Y′ in board coordinates. Fix a large class at c with positive terminal position Y. A row at c′ avoids c by assignment. If Y′≠Y it also avoids Y, since the terminal segments are nested and it has just one terminal term. The possible reflected position 2c−Y lies beyond the central window. If it exists on the board and is distinct from 2c′−Y′, at most one row in the later class contains it by the disjointness just proved. All other rows in this class meet each of the t disjoint remainders of the large class at c. They must therefore have at least t terms. Their negative first distances are at most floor((A−1−i′)/(t−3)), and must be distinct since each is less than the terminal distance. Consequently the bound at c′ is

    δ + floor((A−1−i′)/(t−3)),

apart from the labels Y′=Y and, if a reflected position on the first side is possible, Y′=Y+2(c′−c). We may take δ=0 when T+i−Mᵢ>l at the chosen root, and δ=1 otherwise.

There is one such restriction from each of the a large classes. Their exceptional lists are translates of a fixed set of one or two positions. At most max(0,1+δ−a+1) labels can be in their common intersection. For two distinct translates of a two-point set the intersection has size at most one, and a given point belongs to at most two translates. For a one-point set the same count is immediate. Thus the bound applies after this number of initial entries of the decreasing list at c′.

The implementation sums the slotwise minimum of these caps and the Kⱼ. This is valid for the sorted actual class sizes, since each size separately was bounded by its label's Kⱼ and the list Kⱼ is nonincreasing. A terminal segment takes precisely an initial segment of these allowances. At an ineligible root keep only the original Kⱼ bounds. All two-terminal pairs are charged separately by adding j−1 at terminal j.

A useful further restriction, not needed in this implementation, applies to large classes on opposite sides. For two eligible roots in opposite orientations, suppose the triples of distinguished positions are disjoint. Delete from each class the at most three rows meeting the other triple. The remaining petals are pairwise disjoint within each class. On one side each consists of a left ray and one point on the right, possibly after further deletions. On the other side the roles are reversed. With a and b surviving rows there can thus be at most a+b cross intersections. This contradicts the required ab when both classes originally had at least six rows. Therefore such opposite classes of size at least six require intersecting triples.

## The rows missing the selected roots

At nearest pair p−i,p+j use the maximal run at gap g=i+j. Every row has at least one private position off this run. For a fixed group such a position is used at most once, since any common progression containing the two consecutive anchors has step g. A right private position lies in the uncovered terminal segment for p−i. The central terms consist of the run starting at p+j and continuing to the left. Indeed an additional run term on the right would, by the interval reaching the right endpoint, force the private position also to be part of the run. Test the prescribed masks on this directional run and reflect for left positions.

For each side count available labels F by the suffix prices in [cells198.md](cells198.md). Keep a separate allowance S for rows with only one label, as in [labels215.md](labels215.md). For a right label the run needs L−1 terms, forcing i+(L−3)g<A. Also (i−r)(j−s)≤H. At fixed g the runs have different residues for different nearest pairs. Their positive private positions cannot hit a different run. If at least two groups occur they must have the same label, so at most one row per group, and a witness avoiding the label gives at most h of them. Otherwise allow as many rows as the greatest terminal degree bound among those groups. Sum the maximum of these two alternatives over gaps and orientations.

After summing the unrestricted labels in both directions, use either F or floor((F+S)/2) as the group price. The latter charges at least two labels to every nonsingleton. In [beam241.cpp](beam241.cpp) the calculation is performed twice, once in ordinary units and once with all the rooted charges doubled and the singleton allowance added before halving.

For a fixed far position, its uncovered central endpoints form a suffix. Price this suffix by the sum of the applicable doubling matching, the root-label charges at the included roots and the maximum directional downset count within the suffix. For the latter an upper bound may use a different downset per position. The suffix lengths are nonincreasing on moving inward from the board end. The recurrence of [frame195.cpp](frame195.cpp) maximizes the price over these lengths with a total budget. Enumerate the first large class and its multiplicity on each side, then use the best result at each budget. The two budgets have sum at most D. Maximize over their split and add the two-ray corner count.

## Regular losses and replay

[pier241.cpp](pier241.cpp) has no true exterior labels in this application. At step one it counts all candidate ordinary intervals of length at least three through p. At step d≥2 it counts candidates of length at least L. Each candidate must hit the required masks. If d has an absence decision, remove its candidates entirely in the central window. When r>0 the strip witness forces any measured progression to have a term at or left of p−r or at or right of p+Q. When s>0 reflect this restriction. For any such progression with nearest distances a,b to p truncated to Q, require

    max(0,a−r) max(0,b−s)≤H.

This is the part of its absent rectangle outside the two charged strips. Rounding H upwards is harmless. At least AT−z−e ordinary candidates must remain. For d≥2 subtract the maximum remaining candidate count through a grid point from its usual allowance. These are independent valid losses. Discard an impossible mode or apply the net estimate after these losses. Successive splits on the absence or residue of a central progression cover every mode.

For integration run

    sh make241.sh

Then add this folder to the Python module path, import match241, and in an existing gates calculation use

    if match241.apply(B,G,goal,bonus=0,high=3):
        return goal,0,'match241'

The wrapper requires an exact board n, G.hi=0 and the ordinary direct branch. It allows a band of h up to B.V. The caller supplies a certified target for measured crooked rows minus the unused nonordinary regular allowance. An optional bonus must be independently justified for this same count, and cannot spend a regular loss taken here. The estimate uses the separate largest possible z,e under the deficit limit, then enumerates all feasible arm imbalances and genuine Q. Smaller exact z,e values are covered by those upper bounds.
