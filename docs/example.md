# Checking the 61-point plane bound

This example reproduces the arithmetic of §B.9, “The configuration on sixty-one points” (pp. 494–496). For \(n=61\) and \(k=h=6\), Lemma B.2 gives **\(B_2-2(31-m)\le 1567\)** when \(m\ge26\). The geometric statements about lines and traces are inputs from the proof.

From the directory containing the examples folder, run the following command with Python 3.8 or later. Only the standard library is needed. Leave assertions enabled.

    python3 -IB examples/prices.py

## Reading the output

For every gap \(g=1,\ldots,60\), the script enumerates divisor ideals and takes the least of the three bounds in §A.7 (p. 466), using Lemma 5.9 and the occupancy deduction in §6.15. It retains the largest positive excess at each gap as in §B.2. The ten nonzero values sum to 24.

| Gap | 6 | 10 | 12 | 14 | 15 | 18 | 20 | 24 | 30 | 60 |
|---|---|---|---|---|---|---|---|---|---|---|
| Excess | 4 | 2 | 6 | 1 | 1 | 2 | 1 | 2 | 3 | 2 |

The list calculation retains **all** positive ideals. On each side of the anchor, a step can occur only once. Each clipped excess is at most three plus the positive part of the fee in (40). The base increases from 56 to 59 in (42), so the clipped list bound is already at most \(C_2(r)\). Splitting the slots between the two sides gives

\[
(F_2(7,r))_{r=0}^{6}=(0,62,123,177,230,282,333).
\]

The pair total is \(465\cdot56+31\cdot24=26784\). The 20 whole-line groups raise this to \(Q=26784+6\cdot20(62-25)=31224\). The two rounded bounds are 1522 and 1577. Five added lines force \(m=26\), so the second bound loses \(2(31-26)=10\). The larger adjusted bound is **1567**.

The last line checks the array base 1275 and marginals 56 and 55. When combining cases, §B.8 (p. 493) uses the upper bound
\[
\max_i\{A_i-(b_i-C)_+\}
\le \min\{\max_i A_i,\ C+\max_i(A_i-b_i)\}.
\]
Equality need not hold because the two maxima on the right can occur in different cases.
