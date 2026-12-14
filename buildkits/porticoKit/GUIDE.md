# Portico and Penthouse verification

This component checks finite inequalities for the two propositions on a distinguished point and the five-member reserve. It also gives the three extended endpoint calculations for the common-pair reserve. The mathematical reductions and the remaining cases of the conjecture are separate.

Use the directory containing this guide as the working directory. The Python programs require Python 3.11 or newer and only the standard library. Leave assertions enabled. Full primitive enumeration requires a C++17 compiler with the GCC or Clang bit-count and trailing-zero builtins. The calculations are serial and offline.

## Fast arithmetic and receipt checks

Use either installed hash checker.

    sha256sum -c SHA256SUMS
    shasum -a 256 -c SHA256SUMS

Then run the following commands.

    python3 -IB check_portico.py
    python3 -IB check_labels.py
    python3 -IB reserve.py
    cmp portico/penthouse5.log results/mid56prepB/penthouse5.log

The first command checks the recorded domains, sizes and positive margins of 54, 16 and 42 comparisons. The second enumerates the nine exceptional labels of a five-member class and checks that the two additional trial labels −8 and 14 change no prefix sum. The third recomputes the short-member bound, the quarter-unit reserves and the wider common-pair comparisons using the Penthouse receipts. Its final rows at 37, 48 and 59 include nonpositive margins for the initial independent-residue test. These are resolved by the separate simultaneous-residue calculation below. The two identical Penthouse files allow both the dedicated checker and the avoidance-size ledgers to use their expected relative filenames. They represent one calculation.

## Full verification from source

The shell commands below require a fresh writable directory named `replay`. They preserve the supplied receipts. Stop if any command reports an error.

    set -e
    mkdir replay
    c++ -O3 -std=c++17 portico/window.cpp -o replay/window
    ./replay/window > replay/direct.log
    cmp replay/direct.log portico/direct.log
    python3 -IB portico/verify.py replay/direct.log > replay/compare.log
    cmp replay/compare.log portico/compare.log
    python3 -IB check_labels.py
    python3 -IBu check_portico.py --rerun
    python3 -IB portico/margins.py > replay/locate.log
    cmp replay/locate.log portico/locate.log
    python3 -IB reserve.py > replay/reserve.log
    cmp replay/reserve.log portico/reserve.log

The C++ enumeration checks all remaining longest-progression lengths after the denominator bound and prints both orientations. The counts for sizes 5 through 13 are 1,039, 10, 14, 16, 19, 22, 4, 2 and 0. The comparison checks the generated rows against the Python lists, recalculates the exact weighted clique tables and checks domination by the coarser tables. At board size 59 the five exact exceptional allowances are 180, 186, 282, 337 and 454. The Python tables alone are insufficient evidence of completeness. The C++ enumeration and list comparison are part of the full check.

The rerun command computes each of the three sweeps from source and compares its mathematical output to the recorded rows, ignoring elapsed time. To retain a newly computed Penthouse receipt separately, the individual command is

    python3 -IBu mid56/agents/algebra/check42/penthouse5.py > replay/penthouse5.log

That command repeats the third sweep. A byte comparison of independently timed sweeps is inappropriate. The supplied `check_portico.py --rerun` uses the non-timing fields. The retained Penthouse output predates the removal of two zero-increment labels. The supplied `turrets.py` uses the nine-label formulation checked by `check_labels.py`.

## Thresholds and margins

All thresholds require that every member smaller than the threshold contains the distinguished point. The first two rows also require a second common point distinct from the distinguished point for members of size below five. The second row assumes minimum size five or more. The third row assumes minimum size five or more and requires distinct five-members to intersect in one or four positions.

| Route | Thresholds in order | Largest board size in order |
|---|---|---|
| Portico, ALL | 6, 7, 8, 9, 10 | 24, 33, 42, 52, 59 |
| Portico, MIN5 | 6, 7, 8, 9, 10 | 27, 35, 44, 54, 59 |
| Penthouse | 5, 6, 7, 8, 9 | 29, 30, 39, 49, 59 |

These ranges begin at 22. The source also checks some smaller boards beginning at 18. Larger thresholds imply the smaller-threshold hypotheses. In `fullcastle.log` the two margins after the mode are the ALL and MIN5 margins in thirds. Only the indicated mode needs to be positive. In `portico5.log` the first integer after the mode counts placements requiring a refined comparison and the second gives the final minimum margin in thirds. Their respective minimum margins are 2 and 1. The Penthouse tuple gives the margin in quarters and the number of placements requiring common residues. Its five right-end margins are 26, 14, 1, 2 and 2,751. The three record counts overlap and should not be added as a count of boards.

## Common-pair endpoints

These checks use the six-member threshold with a replacement reserve for smaller members through the same two fixed points. They require the primitive tables verified above. Run them after creating the fresh `replay` directory.

    d=mid56/agents/algebra/check42
    python3 -IBu "$d/endpoints.py" > replay/endpoints.log
    cmp replay/endpoints.log portico/endpoints.log

| Board size | Threshold | Placements | Common-residue tests | Minimum in quarters |
|---:|---:|---:|---:|---:|
| 37 | 7 | 703 | 56 | 1 |
| 48 | 8 | 1,152 | 136 | 2 |
| 59 | 9 | 1,770 | 44 | 38 |

At size 48 the zero-based position and pivot 10 and 25 leave a margin of −61 in quarters before the special progression count. The indices of the two fixed points permit at most 15 short progressions there. Reducing the allowance from 20 to 15 adds 75 quarters and gives 14. The minimum of 2 occurs elsewhere.

To reproduce the underlying tables before the special correction, use the following commands. The generator writes to its current directory, so enter the new directory first.

    (cd replay && python3 -IBu "../$d/endpoint_orig.py" 37 48 59 > endpoint_orig.log)
    cmp replay/endpoint_orig.log portico/endpoint_orig.log
    for n in 37 48 59
    do
        cmp "replay/pairs$n.tsv" "$d/pairs$n.tsv"
    done
    python3 -IBu "$d/endpoint_crosscheck.py" > replay/endpoint_crosscheck.log
    cmp replay/endpoint_crosscheck.log portico/endpoint_crosscheck.log

The six columns of each table give the board size, threshold, distinguished point, pivot, initial margin and best margin before the special correction. The final checker uses a forward recurrence on 46 selected placements and exhausts the common residues when the initial margin is nonpositive. It shares the primitive tables and rooted generator with the main checker. It checks the 19 central-pivot placements on 37 and all placements with an uncorrected margin below 40. The main endpoint calculation checks all 3,625 placements.
