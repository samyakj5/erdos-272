# Joint progression omissions when both avoiding minima are four

Use all the assumptions and notation of the [short-member proof](../dune4/README.md). The original directory dune4 contains the full-board checks for $22\le n\le33$. There are five unresolved pivots. This note gives the remaining proof using the [exterior refinement](../coast/README.md) and the following observations.

In the pair alternative, take $c$ to be an endpoint of the pair nearest to $p$, breaking ties arbitrarily. The ordinary and nonordinary debt of the pair are both charged. In particular, every progression of length at least four in the family must hit this pair.

If $S=\{c,x,y\}$ is the only shorter member and every four-member meets $S$ in at least two positions, the orientation chooses $c$ nearest to $p$ among these three labels. Every avoiding member meeting $S$ only at $x$ or only at $y$ has at least five terms. Thus also apply the minimum-size bound at threshold five to the two corresponding parts of the first-hit estimate in this case. Its further exclusion count already includes the other label. The deficit of progressions is at least the number of otherwise possible ordinary four-members meeting $S$ in fewer than two points, plus the drop in nonordinary capacity on forbidding all such four-members. At a fixed nonordinary step take the remaining suffix, or no entries for an absent step. Otherwise maximize the remaining count over individual residues. A contradiction at a fixed present member discards that branch.

The other alternative for the unique shorter triple has a four-member $Y$ meeting $S$ only in $c$. In the check using $H$ of size four missing $c$, the routine joint counts progression candidates meeting all of $S,Y,H$ in nonempty progressions. It also forbids every four-member whose unique hit on $S$ is nearer to $p$ than $c$, by the orientation of the short-member proof. Apply these tests jointly to every possible ordinary cell and to all the nonordinary lists as above. The sum of the obligatory omissions is a lower bound on the deficit when $S,Y,H$ occur. All inequalities for the other alternatives are unchanged.

## Replay

The first four paragraphs of this note up to the unique-hit alternative are used by lake4. The joint test for that last alternative is added by join4. Each FIXED line proves one full pivot after a fresh run. From each directory first run Bash on build.sh.

| Directory | SHA1 of stairs.cpp | Command |
|---|---|---|
| lake4 | b067b8f03d790910eb31d8399a321260c9a0f4ea | python3 -IBu probe.py 29:4:0:14 29:4:1:14 29:4:2:14 |
| join4 | bbb896c0f76a476f87f01a2cafbde490dc993c96 | python3 -IBu probe.py 25:4:0:12 25:4:1:12 |

Run python3 -IB largeledger.py short4 in the parent directory to verify coverage of all 4,693 choices of board and pivots across $22\le n\le33$. The absence of two distinct pair members is a separate hypothesis.
