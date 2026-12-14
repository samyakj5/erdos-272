# A sharper count of the four-element members

This concerns k=h=4 on the second branch with the pair flag, also called branch 3 in the numerical logs. The assumptions are exactly those of [rods.md](../algebra/rods.md). Every row has at least four points. Each point has a four-point avoider. Distinct four-point rows meet in one or three points, and in the latter case the common triple is an arithmetic progression. Let m count all four-point rows, including regular ones. Write R for the number of crooked rows of size at least five.

The baseline paid n for m. If the available target for R is G, we can therefore close whenever R−(n−m)≤G. The following lemma justifies [four120.py](four120.py).

**Lemma.** If G≥9n−1, then either R−(n−m)≤G or

    m ≤ max(30,10n−20−G).

## The four-point classes

Meeting in three points or equality defines an equivalence relation, because two successive intersections of size three force an intersection of at least two. Call its parts classes. Any two members of different classes meet in exactly one position.

Within one class take two rows P+a and P+b, where P is their common triple. Any third row either extends P or consists of two positions of P together with a,b. In the latter case no further extension of P can occur, so the entire class lies on these five positions. Four different four-subsets of a five-set cannot belong to one class. Otherwise they omit four different points and share one point u. Every triple containing u and two of those four points is a progression. Choose v farthest from u. The three remaining positions would exhaust the possibilities for completing u,v to a progression. These include 2v−u, contradicting maximality. Consequently a class of size at least four consists of extensions of a common triple.

At each position x, the classes through x have disjoint sets of other positions in their rows containing x. An avoider of x thus bounds their number by four.

If every class has size at most two, fix one row. Through each of its four points at most three other classes can occur, so m≤2+4·3·2=26. Suppose the largest size is three. If a class of three lies in a five-set, the rows omit three different points. Any row outside the class meets these three rows in a single point each. It either contains all three omitted positions or none, by comparing the intersection sizes. The first is impossible. It therefore contains one of the two common points. This gives m≤3+2·3·3=21.

Otherwise take a class of three extending P with label set E. Every outside row either contains all three labels and misses P, or hits P in exactly one and avoids all labels. If there is a row E+z, every row of the second type must contain z. Through each fixed point of P all such rows therefore form one class, and the rows through E form one more. This gives m≤3+3·3+3=15. In the absence of E+z each of the three points of P has at most three other classes through it. This gives m≤3+3·3·3=30.

We may now suppose m>30. Call classes of size at least four large. Write S for their number, T for the sum of their sizes, and m₀=m−T. For each large class with common triple P and t labels, every outside four-row meets P in a singleton and misses every label. The only alternative would be the label set itself when t=4. In that case there could be no other outside four-row since it would miss this set, giving m=5.

In particular all labels of a large class are private to that class among four-rows. The large triples meet one another in exactly one. Their number S is at most seven. If they all share x, its four-avoider hits them on disjoint positions. Otherwise for any x on a large triple there is another large triple missing x. It meets the large triples through x in disjoint points. Thus at most three large triples pass through each point of a fixed one, giving S≤1+3·2=7. Relative to a fixed large P there are at most nine other classes, since every outside class occurs through one of the three points, each of which allows at most three. Hence

    m₀ ≤ 3(10−S),     m₀+4S ≤ 30+S ≤ 37.

## Pair costs

The [fixed-pair theorem](../pairs/fixed-pair.md) gives R'≤n−2−j for the measured rows passing through a prescribed pair while avoiding j specified other points. In particular, on a board of N remaining positions, the cost through a root with a list of b possible partners is at most

    C(N,b)=b(N−2)−b(b−1)/2.

Use first hits in the list as usual.

Two further consequences will be used. Rows missing P must contain every label of its large class, so there are at most n−t measured rows missing P. Indeed if at least two such rows exist, their common intersection is a progression containing the labels. This follows by intersecting the progressions obtained with one fixed row. Apply the fixed-pair theorem to that common progression. A single row causes no problem since t≤n−3.

Second, a measured row containing two positions of P cannot contain any but at most four of the t labels. If it also contains the third position of P, a used label must extend P to a four-term progression, with two possibilities. Otherwise a used label must complete the chosen pair to a three-term progression, with at most two possibilities other than the third position of P. Both statements follow by intersection with the four-row at that label. A pair cost at those two positions therefore allows an additional exclusion of t−4 whenever earlier exclusions avoid those labels.

## A second anchored triple

First suppose S≥2 and choose distinct large triples P,Q with t,u labels. If S=1, use the following case whenever two four-rows outside the large class hit the same position x in P and meet in a triple. Take Q to be that common triple and u=2, using the two distinct extension labels of these rows. In either case P and Q meet in a singleton x. A measured row missing Q costs at most n−u in total for that class of rows, by the same fixed-pair argument.

Count through x with its four-avoider. For rows avoiding x that meet both triples use first hits in the two lists P minus x and Q minus x. Charge the rows missing either triple separately. Before the extra exclusions the resulting bound is

    C(n,4)+C(n−1,2)+C(n−2,2)+(n−t)+(n−u)
    = 10n−30−t−u.

For every large triple through x, the four-avoider used there has exactly one hit in that triple. These partners are distinct, and the earlier exclusions in this list are not labels of the relevant large class. For any large triple missing x, it meets P and Q at one position each. The two positions determine the triple uniquely among the large triples, because they intersect pairwise in just one. In the corresponding two-list pair payment the earlier exclusions are positions of P or Q, hence are not labels of this class. Here Q is large whenever there is more than one large class. Thus all the large-class exclusions may be taken together. Their sum is T−4S. We get

    R−(n−m) ≤ 9n−30−t−u+m₀+4S.

If S≥2 then t+u≥8 and m₀+4S≤37. If S=1 then t+u≥6 and m₀+4S≤31. Either way the bound is at most 9n−1.

## A single large triple without a second anchored triple

The remaining situation has S=1 and any two outside four-rows through the same point of P belong to different classes. Thus m≤t+9. Choose an outside four-row through a in P, which exists by taking any avoider of a point of P. Choose an avoider of a, hitting P at b. Count through a first, using this avoider and taking the partner b first. For the second and third positions of P use the three available positions of the outside row through a. Rows missing P cost n−t, and the first pair admits the t−4 label exclusion. Hence

    R ≤ C(n,4)+C(n−1,3)+C(n−2,3)+(n−t)−(t−4)
      = 11n−37−2t.

Subtracting n−m and using t≥m−9 yields R−(n−m)≤10n−19−m. If this exceeds the integer G, necessarily m≤10n−20−G, proving the lemma.

[balcony120.py](balcony120.py) uses the resulting reserve only in direct bounds on the measured crooked rows. The inherited estimates receive no extra credit. G is a lower bound on the actual available target throughout the box.
