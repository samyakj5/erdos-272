# A simultaneous estimate at two or three lattice positions

Use [span258.md](span258.md), [span270.md](span270.md) and [span284.md](span284.md). The only change from span284 to [span288.cpp](span288.cpp) is a sharper simultaneous estimate in rooted when the c-set S is a known candidate lattice, c=2 or 3. That estimate always uses windows of size four.

Let the basic price be min(B,c) as in span284. Its increase to min(B,c+δ) may be placed on the lattice of half the spacing when δ=1. This lattice consists of P and the midpoint residue. Place the further increase up to B on P. These weighted sets can contribute only when they meet S. The code computes out(i), the sum of incident prices of these increases, and debit(i,j), the sum on the sets containing both i and j.

In paying Σ_{i∈S} out(i) a set meeting S in t≥1 positions has been counted t times. Hence subtract at least the largest debit(i,j) over pairs in S. Independently one can subtract two thirds of the sum of these debits, rounded down. Indeed t−1≥2 binom(t,2)/3 for t=1,2,3. Subtract the larger of the two deductions.

For the remaining extra fees at P, write H(i,t) for the sum on sets containing i,t and C_h(i) for the lesser of the incident total and the sum of the greatest h H(i,t) for t≠i. A contributing lattice meets S and every member of size at most h. As before the extra payment is bounded by Σ_{i∈S} C_h(i). Also use the following cases.

1. If some member of size at most h misses S, pay the h largest values of Σ_{i∈S} H(i,t) over t outside S.
2. If some such member meets S just at i, pay C_h(i) for the lattices containing i. Each remaining contributing lattice must meet a point outside S in this member. Pay the h−1 largest values of Σ_{j∈S, j≠i} H(j,t) over t outside S. Consider all choices of i.
3. In the remaining case every short member meets S at least twice. This implies c=3 since every position has a short witness omitting it. Pay the sum of H(i,j) over all pairs from S for the lattices with at least two contacts. For a lattice meeting S at i alone a short witness omitting i has only h−2 positions available outside S. Thus for each i add the h−2 largest H(i,t) over t outside S.

Use the maximum of these case bounds and then the minimum with the earlier sum of C_h. This estimate counts all possible extra fees, independently of the separate deduction in the incident increases.

## Verified uniform regions

Let J be the nonempty ordinary union and z the number of pairs in J contained in no actual ordinary member. For k=h=4, all branches, every 21≤n≤58, the following sufficient conditions prove the target at all values of the ordinary arm lengths and of the number of covered but absent ordinary intervals. The logs refer to the range check in [range262.md](range262.md) with the indicated variants.

| Exterior size o | Largest z covered | Verifier | Rectangles |
|---|---|---|---|
| 0 | floor(n²/12) | [range288](range288o0-12.log) | 12854 |
| 1 | floor(n²/36) | [range287](range287o1-36.log) | 13121 |
| 2 | floor(n²/54) | [range287](range287o2-54.log) | 6582 |
| 0, direct charges only | floor(n²/18) | [direct284](direct284o0-18.log) | 6318 |

The first line uses the present simultaneous estimate with M=8,9,6,7 as alternative upper bounds. Its angular fallback is the same as in range262. The second and third lines use the M=5 direct count from span270 and the projected variant from span285. The last line uses only the multiple-charge argument of span284 and the hull and short-member accounting of range262, without angular decompositions or a projection estimate.

For the first three lines run these commands.

    sh make245.sh
    sh make262.sh
    sh make264.sh
    sh make288.sh
    python3 -IBu range288.py 21 58 0 12
    sh make270.sh
    sh make285.sh
    python3 -IBu range287.py 21 58 1 36
    python3 -IBu range287.py 21 58 2 54

For the short independent route in the last line only these commands are needed.

    sh make284.sh
    python3 -IBu direct284.py 21 58 0 18

## Further nested alternative

In [span290.cpp](span290.cpp) let m=M−1. Define b to be the greatest j in [4,m] for which some candidate lattice of size at most three hits every member of size at most j. Put b=3 if none exists. Define a in the same way for size two. Thus 3≤a≤b≤m. If b<m, trim the prices of all lattices of size at most three by the disjoint witness bound at b+1. If a<m, trim all size-two prices at a+1. With b=3 the two-charge estimate R already applies after the size-three trim. Otherwise use windows of size b+1, which have height at most M. Repeating the argument of span284 gives

    N ≤ min(R, floor((T_{b+1}+(a−3)R₂+(b−a)R₃)/(b−1))).

For a fixed b, the two-charge estimate at a also applies to all smaller a values, because the requirement that every size-two lattice miss a member of size at most a+1 persists. This justifies the early exit without assuming monotonicity of any chosen numerical estimate. The case scores are maximized over a,b as usual. This is an optional separate improvement. The table above does not depend on it.
