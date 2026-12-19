# Public replay of the size-five ledger and associated checks

The [manual workflow](../.github/workflows/five-replay.yml) runs group 12. Its [driver](../examples/replay_ci/five.py) requires fresh output directories and checks all three source inventories. The serial entry points are [the main calculation](five.md) and [the three endpoint comparisons](endpoints.md).

* One job replays all 54 Portico, 16 supplementary and 42 Penthouse comparisons. On the same working tree it regenerates the endpoint comparisons at 37, 48 and 59, including the three tables of placements. The join compares the new outputs against the pinned tables and logs.
* A second job runs the complete [weighted-triple driver](../buildkits/reedKit/GUIDE.md). It compiles from source and recomputes every one of the 2,318 pairs on 25–30. The join checks the exact set of pairs, the numerical outputs for each board and the separate Python refinement at (30, 13, 13).
* Six jobs divide the 1,106 commands obtained from the primary ledger. Each output is bound to its argument list and exit status. Six further jobs use the article's own computation routine for its 935 inputs. D is required in place of B at (51, 8, 25) and nowhere else. The release accepts D only after the designated inconclusive outcome of B.
* The join reads the complete ledger with the released audit option. It checks all 2,041 files and calls the original checks of assigned strata, arithmetic totals and minimum margins. The counts for A, B, D and L must be 275, 274, 1 and 385. The minimum margins for A, B/D and L must be 58, 69 and 29.

The final artifact retains the raw outputs, ledger audit, weighted-triple records and endpoint tables. These computations address their stated hypotheses. Whether every family is covered by those hypotheses is a separate mathematical question.
