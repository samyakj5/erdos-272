# Small first minima on 42–149 positions and large first minima through 69

This supplement addresses the numerical checks used in the large-minima section. It contains the geometric schedules for second minima seven through ten with first minimum at most ten, the local table and acceleration tests listed below, and the direct threshold-eleven and threshold-twelve calculations using two specified points. It assumes the reductions and inequalities in the manuscript.

## Fast checks

From the directory of this guide use 64-bit CPython 3.11 or later with standard libraries and assertions enabled.

    python3 -IB verify.py

This checks the file inventory, both source schedules, the 795 selected output summaries and their hashes, and the identities of 42 arithmetic and implementation tests. The historical summaries give no leaf-by-leaf verification. The check validates the indices and dispositions recorded by the drivers. The second minimum is k and the first minimum is h. Each cell in the two plan files is encoded by 10h+j where j is the witness alternative.

| n | k | h | Alternatives |
|---|---|---|---:|
| 42–50 | 7 | 7 | 27 |
| 51–59 | 7 | 7–8 | 54 |
| 60–65 | 7 | 7–10 | 72 |
| 66–149 | 7,8 | k–10 | 1,764 |
| 91–149 | 9,10 | k–10 | 531 |

The first four rows use 499 invocations of the core schedule and the last uses 296 of the nine schedule. For k=9 and h=9 the last two alternatives share the second-branch estimate. For k=h=10 a single comparison takes all alternatives together. The plan for k=9, h=10 runs the three choices together or separately as prescribed in nineplay.py. The other schedules include separate thresholds and the one-anchor comparison, which are external prerequisites.

## Full offline replay

Use 64-bit Linux, Bash and a GNU-compatible C++17 compiler with 128-bit integers and its undefined-behavior sanitizer runtime installed locally. Set a sufficient stack limit. Supply a new output directory with space for the source tree and rebuilt libraries.

    ulimit -s 65536
    python3 -IBu verify.py --fresh run

A full run performs the fast checks, copies only inventoried source and evidence files into the new directory and builds there. The original distribution stays unchanged. It uses the selected lines of priceplay.py, followed by coreplay.py and nineplay.py in full rerun mode. A stopped invocation leaves a pending log. Completion requires a successful exit from verify.py, exact equality of both ordered summary lists and their terminal lines, and successful execution of all selected arithmetic checks. This serial calculation may run for a long time. Replaying the schedules once suffices.

The checks in priceplay.py are selected by original row number.

* 5–9 give the low prices at eight and nine, the primitive short shapes and the two-arm comparisons.
* 18–24 give the size-nine local prices, allowable overlaps, mixed and architecture-specific witness bounds and the size-eight discount. The thresholds here refer to the mathematics of the comparison.
* 25 regenerates the twenty shortfall tables.
* 27–29 use castle12.py on 22–76, castle11.py on 22–68, and castle69.py at 69. The last calculation resolves the final board by refining two residue classes. Its minimum is 125 at zero-based positions 5 and 34 with residue zero. Do not extend the unrefined second calculation to 69.
* 31–42 verify the interval costs on the five board ranges, the additional charge estimates and the exceptional price lists.
* 43–56 are diagnostic comparisons of accelerated kernels with the corresponding Python functions. These checks give sample agreement only.

The earlier table rows 1–4 and 10–17 use the high-minimum supplements, and rows 26 and 30 require separate fixed-threshold and one-anchor comparisons. The unused options of priceplay.py may refer to files outside this supplement. The selected entry points use only the included sources. Replays for h at least eleven on boards from 70 onward, the small second minima, and the distinct small-board and common-point reductions are separate.

## Source conventions

The algebra and structure trees contain several modules with identical names. Keep their relative layout and the import rules in coreexec.py. In particular, the check42 script directory has its own copy of maple42.py. The Linux sources retain their original arithmetic. The supplied versions omit installation-specific defaults for the unused Mac compiler and LLVM library. The two stored plans use the assigned alternatives. Some larger trials in certlow.py have a nonzero status with unresolved alternatives. Only its documented status two is eligible, and every assigned alternative must separately occur in the successful output. Rejected or unassigned choices in such a trial cannot settle another cell.

The archive proves no identity between a past machine binary and a future build. The full source replay and the mathematical justification of the inequalities are both needed for independent verification.
