# The ordinary interval and a fixed pair

Throughout, every two distinct family members meet in a nonempty arithmetic progression. A crooked row is a member that is not an arithmetic progression. An ordinary member is an interval of at least three terms. The bounds here apply to **all** crooked rows through two given points, with no restriction on the avoiding lengths.

## Exceptional rows for a fixed pair

Let the board be 0 through n−1 and fix x<y with gap g. A position of a row X is spanned if X contains an arithmetic progression through x, y and this position. An unspanned position of X is private among the crooked rows through x,y, by the intersection condition. Define ω(d) to count distinct prime factors, τ(d) to count divisors and

    F(x,y) = #{d | g with ω(d)≥2}
             + Σ_{d | g} ω(d) ( [x≥d] + [n−1−y≥d] ).

At most F(x,y) crooked rows through the pair have all their positions spanned. Here is the argument from the [fixed-pair proof](../pairs/fixed-pair.md) with the two ends of the board made explicit. In such a row its trace on [x,y] is a union of full rays, meaning the progressions of step g/u from x to y for various orders u dividing g. If two maximal orders are incomparable there is a minimal missing ray dividing their lcm. This missing order has at least two distinct prime factors. It cannot be assigned to another row, since the common intersection would contain all its proper divisor rays and hence the whole missing ray.

When there is only one maximal ray of order u, the maximal segment of step g/u through the pair misses a position strictly outside [x,y]. Pick such a position and an order h maximal under divisibility for which the step g/h ray through the pair extends in the row to this position. Then h is a proper divisor of u. In a group with h and side fixed the ratios u/h are pairwise coprime. Indeed the more distant extension contains the nearer position. The common progression through the pair and the nearer position has trace of order gcd of the two orders, so maximality at the nearer position forces that gcd to equal h. There are at most ω(g/h) rows in this group. The board must extend by at least d=g/h on that side.

## A pair contained in the ordinary union for this pair

Suppose the union of the ordinary members containing x,y has length w>0. The trace of any crooked row through x,y on this union is a progression. The intervals farthest to each side have the same trace between x and y, determining the step, and they overlap there.

Consequently, all unspanned payments lie outside the union and a fully spanned row uses only the single-maximal-ray case above. On each side used by fully spanned rows, at least one position outside the union is used by such a row, disjoint from the private unspanned payments. Indeed the missed position used for the exceptional assignment lies outside the union. Thus a charge bound for all these crooked rows is

    n−w + min(2,n−w) (Σ_{d | g} ω(d) − 1).

This is nonincreasing in w. One may always use n−2 by the fixed-pair theorem.

Let J=[L,R] be the union of all ordinary members. All contain a pivot p. Write A=p−L+1, T=R−p+1, o=n−|J| and let z bound the number of uncovered opposite-side pairs. If L≤x<y≤p, use w≥|J|−min(T−1, floor(z/(x−L+1))). The whole left arm is covered, and every omitted right position gives x−L+1 uncovered pairs. Reflect when p≤x<y≤R. If L≤x<p<y≤R, set a=x−L+1, b=R−y+1. For ab>z the pair is covered. If the union through the pair drops i left and j right positions then i<a,j<b and ib+ja−ij≤z. The two uncovered rectangles establish this inequality. Maximizing i+j gives the width bound in `grid`.

## A pair not necessarily contained in one ordinary member

Let C=[i,j] be any interval every row meets, with x,y outside C. Let an actual ordinary member I contain [a,b]⊇C. For each v in C put

    d_v = gcd(g,|v−x|),
    H_v = the progression of step d_v on the hull of x,y,v through those points.

Require two terms of H_v in [a,b] for every v. Equivalently the neighbor v−d_v or v+d_v towards one of the two anchors lies in [a,b]. Let D be the set of attained d_v. Then the number of crooked rows through x,y is at most

    n−(b−a+1) + |C| + F(x,y) + Σ_{d∈D}(τ(d)−1).                 (1)

Remove at most |C| rows which have a private position in C, charging that position once. For each remaining row X, take any v in X∩C. A second row contains x,y,v, so the progression of their intersection forces H_v⊆X. The trace X∩I is an arithmetic progression with step s dividing d_v.

If s=d_v, joining the trace to H_v spans every term of the trace together with x,y. For a fixed d_v=d and a fixed proper divisor s of d, at most one row can fail to span its trace in this way, allowing any progression within the row. To see this, any two H_v of the same step d are nested. When C lies between the anchors they coincide. Otherwise their nearer endpoints agree and they extend in the same direction. The smaller contains a pair of consecutive terms at distance d in [a,b]. Both traces contain the s-spaced subdivision between these two positions. Their intersection is a progression containing x,y and consecutive s-spaced terms. On I its step is necessarily s, hence the whole common progression has that step. Joining it to either trace spans the entire trace in that row. This proves the final sum in (1). All remaining rows either use private unspanned positions outside I or are counted in F.

One further estimate uses just C. If y<i, all rows remaining after the private C payments contain the progression from x through y with step g up to the last grid position at or before i. This follows from H_v⊆X. By the fixed-pair theorem applied to this whole common progression on the board with the private positions deleted, the total cost is at most

    max( |C|, n−2−floor((i−y)/g) ).

The first term covers the case where no rows remain. Reflect for x>j.

## Choice of intervals

Index candidate ordinary cells by (u,v) for [p−u,p+v]. There are A T such cells. The uncovered cells form an upper set of size at most z and at most e further cells are covered but absent. If (a−L+1)(R−b+1)>z for a≤p≤b in J, some ordinary member contains [a,b]. The method `setup` takes a longest interval certified this way. If [p−r+1,p+s−1]⊆[a,b] with rs>e, its r by s rectangle is covered and contains an actual ordinary member. This interval is therefore a valid C. The code also allows rs>z+e, which alone guarantees an actual member. It uses a shortest interval found by the stated sufficient tests. No simultaneous extremal choice of the two actual ordinary members is assumed.

The routines `grid`, `setup`, `apply`, `bridge`, `feeall` in [wing305.cpp](wing305.cpp) take the minimum of these bounds. The same estimates work with any upper z,e and any common pivot of the ordinary intervals.
