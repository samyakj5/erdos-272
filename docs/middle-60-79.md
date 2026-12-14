# Boards 60 through 79 at second minima five and six

Use 64-bit Linux with Bash, Python 3.11 or later, and GNU-compatible
`cc` and `c++` compilers supporting C++17, 128-bit integers and the
undefined-behavior sanitizer. Allow several GiB of memory and a long
serial run. Use a writable filesystem that permits executable files.

From the release root, choose a result directory that does not exist.
The following command uses `fresh79` for that directory.

    (ulimit -s 65536 && python3 -IBu buildkits/verify79.py fresh79)

The driver checks short supports, rebuilds the native routines, runs the
auxiliary checks and all comparisons, then audits the generated files
with both readers. Keep the source directories unchanged. Each attempt
requires a fresh output path.

Require a zero exit status and these final lines.

    Checked 684 fresh output files with 11071785 boxes.
    Matched all 660 comparisons including the margin calculation.
    PASS 660/660 schedule and support checks, full replay receipts matched.

The 684 records comprise 656 whole ranges, 27 parts covering three
comparisons on board 61 and one direct calculation with margin 10685.
The result directory retains the phase logs and the generated replay
tree. See the guides in `buildkits/proofN61` and `buildkits/replay79`
for individual checks.
