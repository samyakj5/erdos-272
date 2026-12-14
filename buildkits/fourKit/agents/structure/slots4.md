# Four charges through a common point

This is an extension of [onepair.md](onepair.md) for the smaller integer boards. We assume n≤91, every two distinct members meet in a nonempty arithmetic progression, and the members are distinct. Only the members through a fixed point c are considered. Reflect the board so its two available lengths from c are A=t−1 on the left and B=n−t on the right, with A≤B, and put N=n−1.

Let R count some crooked members through c of size at least L. An unspanned pair of a rooted member is a pair off c whose endpoints and c lie on no progression in that member. These pairs are private even against other members through c. Let F bound the total number of distinct pairs available for such charges.

For L≥5 equation (3)'s pair argument in onepair.md immediately gives

    3R ≤ F + floor(N/6) + floor(N/2)+floor(N/3)+floor(N/4)+floor(N/6).

Indeed the only one-charge exception of size at least five has the form d times {0,1,2,3,4,6} about c. Its signed d satisfies −A≤6d≤B. This is the extension used by [crest91.py](crest91.py).

For L≥6 we prove the following bounds, used by [crest4.py](crest4.py). Floors in the definitions are denoted by brackets.

    P₁ = [N/6],
    P₂ = min([A/4],[B/2]) + min([B/4],[A/2]) + [N/4]+[N/6],
    P₃ = 2[A/2] + sum over k=3,4 of (min([A/4],[B/k])+min([B/4],[A/k]))
                 + sum over k=3,4,6,8,10,12,3 of ([A/k]+[B/k]).

Here 3 appears twice in the last list. Then

    3R ≤ F + P₁ + P₂,            4R ≤ F + P₁ + P₂ + P₃.

We show that at most Pⱼ rows have at most j unspanned pairs. The argument for P₁ is above. All small finite checks and counts of the slots are in [slots4.py](slots4.py), run with Python assertions enabled.

## Classifying the rows

Translate c to 0. Choose a nearest nonzero point d with either sign, allowing ties. Work temporarily in units of this signed d. Let [−a,b] be the maximal consecutive segment at integer spacing containing 0,1. There are r≥1 other points, called exterior here. A progression through 0 and 1 in the row must have step one, so every exterior point yields an unspanned pair with 1, and also with −1 if a≥1. Thus r≤3, and r≥2 forces a=0.

**One exterior point y.** There are m=a+b≥4 nonzero points on the segment, so y spans with some i there. If y is nonintegral, it must be in a progression through 0 and i with nonintegral step, for which it is the only nonintegral term. In fact y lies between 0 and i. Otherwise the step seen going from 0 toward i is integral, since y is not between. The first step toward i must be y and the second must be integral. Every odd multiple of y is nonintegral, so i=2y. Thus there is just one possible partner. This forces m=4 and exactly three unspanned pairs. After choosing d to point toward y when both nearest terms are available, the only possibility is y=3/2. Indeed |i|≤4, 2y is odd and |y|≥1. If the nearest term is unique, the integral segment is on its side so y is there too. Charge the unspanned pair (2g,3g) on the original board, with d=2g, costing at most [A/3]+[B/3] slots. This accounts for the extra 3 in P₃.

If y is integral, a progression reaching it through 0 and i has integral step dividing gcd(i,y), and step one is impossible. When it has positive y, the step cannot be smaller than y−b. For negative y it cannot be smaller than −a−y. Hence h=max(a,b) gives |y|≤h+b for positive y and |y|≤h+a for negative y. When a>0 we may reverse the signed d to make y positive. In the remaining negative case a=0 and y≥−h. These choices exactly justify the integer ranges −h≤y≤b+h and a+b≤n−2≤89 in verify. The program skips [−a−1,b+1] by maximality. Four positions among 1,…,min(h,13) coprime to y already force four unspanned pairs on the longer side. Otherwise count every i in the segment off zero at which the gcd is one or is too small for the required step. The resulting possible y are

    at most two unspanned     −2, 4, 6
    at most three unspanned   −4, −3, −2, 3, 4, 6, 8, 10, 12.

Use the unspanned slot (d,yd) in original coordinates. At any negative y the segment contains 4d, since a=0 and b≥4.

**Two exterior points.** Now b≥3. Besides the two pairs with 1 there is room for at most one more unspanned pair. Some exterior point y therefore spans with all of 2,…,b. In particular it spans with 2. The step is two since the only smaller possible step at least one is the prohibited step one. Thus y is even. It spans with 3 at step three or 3/2, so is divisible by six. A negative y would force the three negative terms −2,−4,−6, impossible. A positive y can be at most the second even term beyond b. Thus b+2≤y≤b+4, and gcd(i,y)>1 for all i in [2,b]. The latter is necessary even if the other exterior point is fractional, since otherwise every step through 0,i,y is at most one. The final check in verify leaves only y=6. Use the slot (d,6d). If at most two unspanned pairs were allowed then both exterior terms would meet the conditions for y, impossible.

**Three exterior points.** Now b≥2 and all three exterior points span with 2 at step two. Thus all are even. If b≥3 they also all span with 3 and would be divisible by six, impossible since the extension at step two to each side has its first new term and three extra terms would force two consecutive even multiples on one side. Hence b=2. If some term is negative, −2 occurs, otherwise 4 does. Use the corresponding slot (d,−2d) or (d,4d).

## Counting

Every slot is an actual unspanned pair, so its charge is unique. A positive integral y=k costs at most [A/k]+[B/k] by the available board positions, or at most [N/k]. A negative y=−k with the segment reaching 4d costs at most min([A/4],[B/k])+min([B/4],[A/k]). For P₃ allow the possibility of only 2d being required at y=−2. The count for this is at most 2[A/2]. This proves the displayed bounds. For the four-charge version, each row misses one unit for each applicable allowance among P₁,P₂,P₃, since every crooked rooted row has an unspanned pair.

## Use with an ordinary interval diagram

In the notation of dice26.py, the root is in the ordinary union J if its nearer board depth t exceeds the exterior count upper bound o. Let d be a lower bound on its nearer depth within J, including itself. Every uncovered neighbor of c in J lies opposite the common interval pivot from c. If there are u such neighbors, each forces at least d uncovered edges in J by extending in the direction past c. These strips are disjoint for different neighbors. If an unspanned pair avoids the exterior and these neighbors then both endpoints are covered together with c separately. Any ordinary interval covering the endpoint pair then suffices if c is between them. If both endpoints lie on the same side, the interval covering the farther endpoint together with c suffices. Thus each such unspanned pair is an uncovered edge disjoint from the charged neighbors. With at most z uncovered edges available take

    F = (o+u)(2n−3−o−u)/2 + z−ud.

This is free in the program. The estimate applies to the actual rooted count of rows at least L even when the off-root estimate uses an adjustment to the budget. Keep all earlier tests in dice26.py and tide28.py. In crest4.py the routine prices returns the two total exception counts to add before division by three and four. At L=5 keep the three-charge estimate and use a vacuous four-charge estimate. The classification check is executed by prices upon its first call with L≥6.
