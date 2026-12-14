# The four-member first branch on 23–29 points

The setup, short cases and charge formulas are those of [wing305](wing305.md), [wing311](wing311.md), [wing328](wing328.md), [wing335](wing335.md), [wing345](wing345.md) and [wing364](wing364.md). Take h=k=4 and use a pivot in the common intersection of the hulls of all members. In the first branch there is a member of size below four or there are two four-element members meeting in a pair. This note and [wing401](wing401.md) apply to the following two scopes.

* On n=23,24,25 use only the case where every member has at least four elements, some two four-members meet in a pair, and **no** four-member has a partial trace on any such pair. A partial trace on a pair means exactly one element of it. This is the twin case of [twinfoil](../../independent/twinfoil.md) with at least one twin pair. The program uses mode 3. This assumption is made only for four-element members.
* On n=26,27,28,29 use all of the first branch, including short members, partial traces and twins. The program uses mode 0.

All passes below are conditional on their stated inputs. The odd-intersection case is separate.

## Direct bounds and missing cells

Write B(n) for binom(n,2)+ceil(n/4). Account for regular members by the ordinary intervals of length at least three and the nonordinary progressions of length at least four. Reserve short regulars separately as in wing305. For each pivot p let R(p) be the maximum nonordinary count, calculated by summing the largest number of such progressions with hull containing p in a single residue at each step. This bounds the actual count since all progressions at a given step meet. The bound can be reduced by requiring compatibility with specified witnesses and with the ordinary grid.

For short cases, the direct charge including the short reserve is at most 10n−39 by wing305. In the remaining case choose actual four-members P+D and P+E where P,D,E are disjoint pairs and + denotes disjoint union. The rows missing P hit D and E. Charge their first hit in D, then their first hit in E. By [paircost](../pairs/gap22/paircost/README.md), each fixed pair in four-or-larger rows costs at most n−3 minus all previous exclusions, with an extra unit in the stated exceptional configuration. For a list of partners ordered by distance from the fixed root, the total of the extras is at most one since n≤36. The four off-P charges have prior counts 2,3,3,4. Their sum is at most 4(n−3)−12+2=4n−22.

If a four-member T contains just b of P={a,b}, first charge through b using any four-member missing b, then through a off b using the other three points of T. The two lists cost at most 4(n−3)−6+1 and 3(n−3)−6+1. With the off-P terms this gives at most 11n−53. Otherwise a four-member V missing both a and b exists. Charge through a by V, then through b off a by V, using minimum length five for the latter. The total including the off-P terms is at most

    4(n−3)−6+1 + 4(n−4)−10+1 + 4n−22 = 12n−64.

This upper bound is at least the preceding two. All these direct orders are used solely to bound the starting counts. Where the program uses an arbitrary order, it tests the exceptional unit separately in each pair cost. For K=4 or 5 it may add one only for a gap g=6,12,18 with the two extension positions and the three indicated interior positions of paircost available. The three interior offsets from the left anchor are g/3,g/2,2g/3.

Thus the result follows immediately when the ordinary count is at most B(n)−R(p)−12n+64. The routine geometry in block401 computes this exact threshold by counting length four and then longer terms separately. For the empty ordinary case on n=26..29, the coarser bound below also suffices and can be checked directly.

    for n in range(26,30):
        R = sum(sum(min(h,v+1-h) for h in range(4,v+1))
                for d in range(2,n) for v in [(n+d-1)//d])
        assert 12*n-64+R <= n*(n-1)//2+(n+3)//4

For a nonempty ordinary union use the missing-cell subdivision of [wing393](wing393.md) with two changes. Its minimum length is three, so the exterior count o is at most n−3. Missing cells include the short prefix i+j<2 and at least min(A,2)+min(T,2)−1 covered cells on the two axes. Here A and T are inclusive arm lengths and i,j start at zero. The upper bound on uncovered cells is (A−1)(T−1). The subdivision and the rules for the z and e upper bounds and the sum q=z+e are exactly as in wing393. The root bound above makes all starting omissions valid. A rejected witness of loss L for which 12n−64≤goal+L cannot occur in any counterexample to this box. Thus removal of these witnesses prior to selecting any prescribed four-member is safe.

## Empty ordinary case for 23–25

Use [sparse398.py](sparse398.py) with [wing398.cpp](wing398.cpp), [wing398.py](wing398.py) and [cover393.hpp](cover393.hpp). Build and run as follows.

    sh make398.sh
    for n in 23 24 25
    do
        python3 -IBu sparse398.py "$n" 0
    done

The local evidence is [sparse398_23.log](sparse398_23.log), [sparse398_24.log](sparse398_24.log) and [sparse398_25.log](sparse398_25.log). The pivot passes from the midpoint to the first position by reflection. The input embedding uses the whole board as its auxiliary rectangle and sets z=e=q=AT as separate upper bounds. The ordinary count is zero. The grid imposes no actual ordinary coverage and all mandatory windows disappear. Vacancy and joint ordinary compatibility return true. The requirement to hit the auxiliary union is automatic. The only remaining restrictions on a single witness or mark from missing cells are implied by counting disjoint forbidden cells in the full AT rectangle. In particular the mandatory-arm test in the header requires z<AT. The regular compatibility and unordered pair charges therefore still apply.

For this version the twin price uses the same partner list V in the two orders of the roots, with the alternative length-five bound in wing328. If a triple a,b,y is crooked, at most one four-member contains it, and no other row can contain it if that four-member is crooked. The exception can be paid by one plus the minimum-five bound with b excluded, or by the minimum-five bound alone if no crooked four-member occurs. In this formula one plus floor((body5−1)/2) is at least floor(body5/2), so covers the latter alternative as well. The witness-order calculation uses the one-label restrictions and mandatory occupied rays of [wing390](wing390.md). It permits intersections of cardinality two. In the twin case it excludes the split of its known pair only in a four-member. It applies the special restriction for nonordinary progressions only to those of length four.
