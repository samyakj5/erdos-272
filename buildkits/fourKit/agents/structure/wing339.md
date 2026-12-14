# A second-branch split and a joint private-position price

Use [wing335](wing335.md) with k=h=4. Version 337 adds the split below for the second branch, including both of its alternatives. Versions 338 and 339 add the joint position estimates to 334 and 337 respectively.

## Large families of four-members, versions 337 and 339

Let W be the family of all four-point members. We are in the second branch. All members have size at least four. Every point has an avoider in W. Two distinct members of W meet in one or three positions, and a triple intersection is an arithmetic progression.

If |W|≤13, reserve 13 for the whole of W. Count only the nonordinary regular members of length at least five in the regular allowance, and only crooked members of length at least five in all pair charges. The ordinary count can remain unchanged. The witness argument of wing311 still applies because all measured members meet every witness. In particular the cap5 bounds may be used throughout this calculation.

Suppose |W|>13. Some two witnesses meet in three points. Indeed, if all intersections had size one, at most four witnesses would pass through each point x, as their parts off x would be disjoint and would all hit an avoider of x of size four. Counting through the four points of a fixed witness then gives at most 1+4·3=13.

Choose a triple D with the largest number u≥2 of extension points Q, so D+q belongs to W for q in Q. The triple D is regular. Every member of W disjoint from D contains all of Q. Every member hitting D once misses all of Q. A member hitting D twice must contain all of Q and thus u=2. We claim one of the following occurs:

1. Distinct points d,e of D occur as singleton hits on D by witnesses.
2. There are two distinct witnesses disjoint from D.

If neither occurs and no witness misses D, suppose first there is a singleton hit d. A witness avoiding d must hit D twice. It consists of the other two points of D and the two points of Q, so it misses the witness giving the singleton hit. If instead there are no singleton hits, the avoiders force u=2 and every two-element subset of D occurs together with Q. All five four-subsets of D∪Q would be witnesses. This is impossible since then every triple of those five positions would be regular.

It remains to consider just one witness V disjoint from D. Then u≤4. No witness can hit D twice since it would meet V in exactly two points. All singleton hits are on at most one point d. Each such witness hits V outside Q, so contains one of at most two positions y there. For fixed d,y the witnesses containing both have pairwise intersection three. They either extend a common triple or lie in five positions. Indeed, take two of them extending a triple by two labels. A member not containing that triple must use both labels and two points of the triple, precluding any third extension of it. In the first case the maximality of u gives at most four members, and in the second at most three contain d,y. Altogether |W|≤4+1+2·4=13, again impossible.

In case 1 write D={d,e,f}, with witnesses d+X and e+Y that meet D in just d and e respectively. Charge the crooked members through d by e+Y, through e off d by X, and through f off d,e by X or Y. Off D they contain any two chosen points of Q. Hence the total is at most

    (4n−14)+(3n−12)+(3n−15)+(n−5) = 11n−46.

The routine `inward` uses the star bound at d and the partial bounds at e and f. At f one may use either partial bound and the raw charge with two prior exclusions. It minimizes over swapping d,e, then maximizes over the singleton-hit choices. The price for off D is bounded also by the pair price of any two extension points. The two corresponding witnesses give a joint regular loss.

In case 2 the two witnesses disjoint from D meet in a triple E containing Q, since their intersection has at least two points. Thus E is a regular triple disjoint from D. Its two distinct extensions r,s here lie outside D. Charge crooked members hitting both D,E by the lists D,E, costing at most 9n−36. This is also bounded by the sum of individual pair prices across D,E. Members missing D contain any two extension points of D in E. Members missing E contain r,s. The last two costs are each at most n−5 and the corresponding pair prices. The raw total is again 11n−46.

Consequently in the large calculation one may initially discard a four-member whose regular loss alone suffices at this raw total. The arrays `corona`, `triple` and `extra` use only retained extension candidates. If the large test is inconclusive the code can instead rerun the original unrestricted witness calculation for the full second branch.

## Joint payment in versions 338 and 339

The header [cover338.hpp](cover338.hpp) takes the marked-pair routines from [lockcover.cpp](../../independent/lockcover.cpp), in a separate namespace. They use the divisor ideals and viable free labels of [keystone](../../independent/keystone.md). For each pair use the maximum of bonus minus occupied count over the ideals as the initial tax. In the code this is the maximum of `v.bonus−pop(v.m)`. The empty ideal gives zero.

The call to `marked` uses minimum sizes four and five and the chosen global hull pivot p. Use each returned cap without deductions for previous exclusions. For its second price, deduct the number of prior exclusions before halving. This is the doubled price whose occupied-position argument is independent of the larger fixed forbidden set from the ordinary union. The independent price `conditional5` retains the earlier result for a unique bad position. In particular a new length-five cap cannot automatically be applied to a class containing a four-member. It is used directly only when the measured minimum size is five, as in the small case above or in an off-twin class.

## Replay

Stage [cover338.hpp](cover338.hpp) with the version files and use the same dependencies and conventions as in wing335. For example,

    sh make338.sh
    sh make339.sh
    python3 -IBu tasks305.py 39
    python3 -IBu tasks311.py 39
    python3 -IBu range338.py 39 5 17
    python3 -IBu range339.py 39 5 17

The Python drivers use the ordinary mode, zero. The native second-branch routine also offers diagnostic modes 1 for |W|≤13 and 2 for |W|>13. A pass in just one diagnostic mode does not cover the whole branch.
