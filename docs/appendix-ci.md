# Public replay of Appendix B

The [manual workflow](../.github/workflows/long-replay.yml) checks group 16 on boards 60 through 79. See the [coordinator](../examples/replay_ci/appendix.py), [single-machine instructions](middle-60-79.md) and [released label selector](../buildkits/replay79/GUIDE.md).

The worklist contains 660 comparisons. There are 656 unsplit searches, three searches on board 61 split into 27 intervals, and one direct calculation on that board. Thus 684 outputs are required. The partition checks include the endpoints and gaps of the intervals. Board 61 uses the strict replacement for 5051 and a direct margin of 10,685 for 6101.

Twelve machines each run one list through the release's labelled run mode. Each builds the necessary source profiles from scratch and checks the comparison constants and output records. The original box counts balance the assignment. Every new value must be computed and checked. In a separate job the release's auxiliary routine regenerates the signed patterns and scalar tables. That job also checks the short supports and their counts.

The join verifies all assigned labels and every row of every log. It then calls the original unfiltered audit and the separate [check660 reader](../buildkits/check660.py) on the joined files, including the regenerated auxiliary data. Both readers must succeed, with 11,071,785 boxes and no incomplete output. See the final artifact for the logs, scalar tables and reader transcripts.

The two readers check the emitted evidence. They do not independently rederive every unprinted search step or prove the paper's reductions.
