# Public replay of the size-six pivots

The [manual workflow](../.github/workflows/pivots-replay.yml) runs groups 13 and 14 in the [log index](logs/README.md). See the [partition and join](../examples/replay_ci/pivots.py) and [per-command records](../examples/replay_ci/batches.py). The serial alternatives are [the lower comparison](six.md) and [the upper comparison](pivots.md).

## Lower comparison

Four runners regenerate 66 common-pair and 423 short-or-split logs. Old durations are used only to balance the machines. At the join, the released lower driver computes the rank check, its independent comparison, shape and tariff checks, and the sums over each band. The 423 rank pivots have 583 rectangles and 503 leaves. The runner transmits the exact stdout for each distributed command, including its timing fields. The released comparison drops only the designated timing fields.

## Upper comparison

Seven runners divide the 705 ordinary inputs by their indices in the released order. Three more runners compute nine root segments for six supplemental inputs. Each builds and hashes the shape masks. On the joining machine the release code regenerates the masks, Penthouse and fee calculations. For the ordinary inputs, the join checks 467,381 trials, 176 base certificates and 175 zero-trial records. It combines the supplemental segments, including the two disjoint parts at 45 with pivot 19.

The sole overlap is the key (46, 7, 8, 19, 6). The union must agree exactly with all 710 keys from the mathematical schedule, including the 539 keys with last entry six and 171 with last entry seven.

## How to inspect the run

Use the final job and its artifact. The join checks the scheduled working directory, argument vector, stream mode, exit status and output digest of each distributed call against the full release drivers. It passes the original bytes to the validators. It fails for missing or duplicate calls, changed commands and unused results. The artifact includes the command records, raw logs, rank outputs and shape files. This run checks the pivot computations under the paper's hypotheses. It does not establish those hypotheses.
