# Uniform ranges from ordinary coverage

Take the two largest minimum avoiding lengths k,h both equal to four. Every position has an avoiding member of size at most four. Two specified positions c,u occur in all members of size below four. The statement here covers all possible numbers of pairs and triples. Let J be the union of the ordinary members, meaning step one and length at least three. Assume J is nonempty and write o=n−|J|. Let z count pairs of distinct positions of J contained in no ordinary member. For all 21≤n≤58 this calculation proves the target binom(n,2)+ceil(n/4) in the following regions.

| o | Upper bound on z | Rectangles checked | Log |
|---|---|---|---|
| 0 | floor(n²/16) | 12382 | [full](range271o0-16.log) |
| 1 | floor(n²/38) | 10723 | [one exterior](range271o1-38.log) |
| 2 | floor(n²/56) | 6246 | [two exterior](range271o2-56.log) |

No hypothesis about the number of covered but absent ordinary intervals is needed. This is a partial range theorem. Larger z or other k,h require separate arguments.

## Pivot, budget and subdivision

The ordinary notation and the short reserve are proved in [span258.md](span258.md). Here choose an integer p in the intersection of the hulls of **all** members. Such a p exists by pairwise intersection of the closed integer intervals. In particular every actual ordinary interval contains p. Each arm including p is covered by an ordinary interval reaching its endpoint, so z is precisely the number of uncovered opposite cells, independent of which common pivot is used. Reflect to arrange A≤T, with A+T=n+1−o. This permits all displacements of J on the board.

Use measured length four for nonordinary regulars and crooked rows. The usual nonordinary regular allowance R is the sum at each step d≥2 over lengths j≥4 of min(j,v+1−j), v=ceil(n/d), up to length v. For a fixed p and d the actual regulars lie in one residue and must span p. Count every progression from a≤p whose last term is at least max(a+3d,p+(a−p mod d)), where the modular remainder is in [0,d). Sum within a residue and take the maximum over residues. The sum over steps is the function hull. The direct count may thus reclaim a bonus R−max hull(n,p) over A−1≤p≤A−1+o with positions indexed from zero.

For a rectangle lz≤z≤uz and le≤e≤ue, let B=binom(n,2)+ceil(n/4)−AT+lz+le−R. Test the ceilings at the upper endpoints and the allowed budget at the lower endpoints. Begin with all A, with 0≤z≤min(zmax,(A−1)(T−1)) and 0≤e≤AT−1. Tighten z+e≤AT−1, since at least one ordinary is present. Bisect unsuccessful rectangles down to exact values. A PASS requires no open rectangle at any A.

The direct test uses [span270.md](span270.md) with M=5. Test the unrestricted ceiling against quota(n,B+bonus) or test it against B+bonus−1 together with the through-two ceiling against B+bonus−n+1. These alternatives follow from the shorter-member count in span258. For later net estimates the bonus is already included in any direct candidate. Use quota(n,B) with the original B for a net test, since the regular shortfalls are then part of that candidate.

## Projection tests

Split measured crooked rows by whether their intersection with J is crooked. The crooked-projection upper bound is the projection variant of span270 using only two charges. For progression projections use [pier225.md](pier225.md), with the strip and length-three conventions of [pier234.md](pier234.md), the simultaneous ceiling argument at weight t=4, and the pivot restriction above on all actual regular candidates. It gives a net ceiling after subtracting R minus the actual nonordinary regular count. No further bonus is taken. In the first projection test the least Q with (A−Q)(T−Q)≤uz supplies a covered square. Use zero strips and no declared central regular. No actual ordinary interval inside this square need be assumed.

For a through-two estimate when c,u both lie in J, all singleton-label cores of the counted rows meet {c,u}. Thus use two in place of four for the singleton-core argument. At each fixed label and step only two residues are needed, and at most four intervals by the edge packing. The other parts of that net estimate do not depend on the singleton parameter. If either position is outside J, use the usual singleton price and the exterior-rooted version of the crooked projection price. Take the worse sum over both placements and the minimum with the direct through-two net ceiling.

The final option uses the angular projection estimate of [match241.md](match241.md), [match243.md](match243.md) and [match245.md](match245.md). In this option Q is the true largest covered square, r,s are the strip sizes of the whole measured crooked class and H=e−Q(r+s)+rs. Test every Q with (A−Q)(T−Q)≤uz and with the updated upper bound Z=min(uz,(A−1)(T−1)−(Q−1)²) at least lz. The adjustment counts the covered opposite cells of the square. For every feasible Q check every r,s with Q(r+s)−rs≤ue, up to reflection for equal arms. This option is declared unsuccessful if a necessary central witness or the small strip condition cannot be guaranteed. The net price for progression projections uses H rounded upwards to a multiple of four. It requires at least AT−Z−ue candidate ordinary intervals, all of length at least three.

The mode subdivision in [match262.py](match262.py) begins with no restrictions. Each chosen step d uses a central progression residue t in coordinates p−x or the absence of measured regulars of that step inside the window. If needed, split an absent step further. Either no measured regular of step d is contained in J, encoded by −2, or one is contained in J with a specified residue t, encoded by d+t. The angular upper bound from before this further split remains valid. In [pier262.cpp](pier262.cpp) remove all such J-contained regular candidates in the −2 case. In the d+t case require every regular candidate to hit that residue in J and every singleton core to hit it too. Its single exterior point cannot meet a progression inside J. Continue to exclude central candidates of this step. These options exhaust all possibilities even when no measured regular at this step occurs anywhere.

## Replay

Run from this directory, using Python 3 with assertions and a C++17 compiler. The build scripts use LLVM bitcode on macOS and shared objects on Linux. No other native libraries from this project are required.

    sh make270.sh
    sh make264.sh
    sh make245.sh
    sh make262.sh
    python3 -IBu range271.py 21 58 0 16
    python3 -IBu range271.py 21 58 1 38
    python3 -IBu range271.py 21 58 2 56

The final three numbers on each total line give rectangles checked, numbers of board sizes still open, and elapsed seconds. Each of these runs logged zero open board sizes. The earlier [range262.py](range262.py) uses the original two-charge direct price and the earlier projection price. [range273.py](range273.py) substitutes the general M=7 charge for the direct bound.

For an independent simpler region using only the multiple-charge proof and the through-two short reserve, build just span272 and run

    sh make272.sh
    python3 -IBu range272.py 21 58 0 26

This needs no angular calculations, projections or hull bonus. The [log](range272o0-26.log) verifies 5978 rectangles with no open board size.
