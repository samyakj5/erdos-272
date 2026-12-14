# Reproducing the calculations

The proof in [§9](paper/Erdos-272.pdf#page=456) starts with a putative counterexample. Choose two distinct points whose smallest avoiding members have the largest sizes. Call these sizes $h\ge k$, counting ties. The three witness alternatives and the allowed ranges of $k,h$ specify the numerical comparison. One comparison can cover several alternatives or many positions. Counting files, boxes or alternative codes alone cannot establish that the comparisons cover every family.

## Prepare the files

Use a clean, case-sensitive 64-bit x86 Linux filesystem. Keep the absolute path short, free of whitespace and fixed for the duration of each run. Files with a colon in their names, hard links, temporary executables and locally built shared libraries must work. Use Bash, GNU coreutils, 64-bit CPython 3.11 or later with assertions enabled, Go 1.23 or later, and GCC with C++17 and UBSan support. Make `python3`, `go`, `gcc`, `cc`, `g++` and `c++` available on PATH. See [Lean](docs/lean.md) for separate dependencies. All mathematical calculations use local inputs. Fetch the release files and the pinned Lean dependencies in advance.

From the root of the checkout run

```bash
set -euo pipefail
unset PYTHONHOME PYTHONPATH PYTHONOPTIMIZE
export PYTHONNOUSERSITE=1 LC_ALL=C.UTF-8
umask 077
ulimit -s 65536
python3 -ISB verify.py smoke
python3 -ISB verify.py unpack ../assets
python3 -ISB verify.py check
```

The paths assume a sibling directory `assets` containing the six release archives. If you already unpacked them, use `check` directly. The two commands verify the archive members against the inventory committed with the paper. Work on disposable copies after the integrity check. The arithmetic programs in the guides require writable directories. Run unrelated groups in separate copies if you parallelize. Each command must exit zero. Check the stated final counts and any intermediate conditions in the relevant guide. Interrupted runs give no conclusion.

## Order of work

Read the proof alongside the guides. Each row links to complete commands and expected results. Use the commands there in preference to older examples embedded in the source packets.

| Part of the argument | Guide | Required evidence |
| --- | --- | --- |
| §§1–3. Definitions and the two outer ranges | [Lean](docs/lean.md) · [Scope](docs/bridge.md) | Check the exact statement, dependencies and fresh kernel replay. The supplement is optional for the computer-assisted proof. |
| §4 and the small common-pair cases in §8 | [21 through 24](docs/small.md) | All 825 scheduled files, the separate root 166 calculation, 38 fresh native checks and the residual list |
| §§5–6. Preliminary reductions and shared prices | [Pairs and prices](docs/prices.md) | The small-board checks, the bounds through 53, 59 and 69, and seven supplementary calculations. Run this shared block once. |
| §6. Geometric comparisons below 150 | [Middle geometry](docs/geometric.md) · [Common five-set](docs/mixed.md) | 499 and 296 groups covering 1,917 and 531 choices, and the common five-set calculation for 41 choices |
| §6. Long avoiders on 70–149 | [High avoidance](docs/upper-70-149.md) | All 83 generated digests, contacts and residual comparisons |
| §§6 and 9. Upper range | [Direct](docs/upper-direct.md) then [geometric](docs/upper-groups.md) | The five direct phases and 256 groups covering 8,994 primary codes. The 266-group option includes redundant archival groups. |
| §7 and Appendix C | [Size four](docs/four.md) · [Diagnostic](docs/spark.md) | The independent common comparison, all 9,814 results and 171,344 supplementary inequalities. Include the diagnostic safety check. |
| §8. Small boards | [Weighted triples and size five](docs/five.md) then [size-six endpoints](docs/endpoints.md) | The sweeps, all 2,041 size-five inputs and the three endpoint comparisons. Keep the same copy for both steps. |
| §8. Further size-six reductions | [Lower range](docs/six.md) · [Upper pivots](docs/pivots.md) | Both pivot arguments and the union of 705 ordinary and six supplemental inputs with one overlap |
| Appendix A | [80–149](docs/middle-80-149.md) | 2,310 alternatives, 669,882 boxes, no unresolved entries |
| Appendix B | [60–79](docs/middle-60-79.md) · [A worked example](docs/example.md) | 684 results giving 660 comparisons, including the direct calculation at $(n,k,h,j)=(61,6,10,1)$ |

The 61-point example can be run on its own. It is a check of specific price bounds. It does not replace the 60–79 calculation. The thorough diagnostic in the size-four guide runs a guarded search over all the listed placements. Appendix C explains the shorter check used in the original calculation.

## Detailed numerical comparisons

For an additional check of the printed values in Section 6, run the following from the release root after checking the source hashes.

~~~sh
python3 -ISBu examples/tables.py
~~~

This uses the same price routines as the full calculation. It also checks ten interval minima at their displayed coordinates, 19 tail entries, the parity calculation for 69 points, the 152 comparisons for the one-sided deduction at size seven, and the nine label pairs with costs. The comparisons of unrestricted and located prices apply only on 42–79 at the indices used in the paper. The lists of expected values are in [the script](examples/tables.py).

## Reading the results

- **Integrity.** `FILES.json` records the byte length and SHA-256 of every included input except the inventory itself. A null archive field means the file is in Git. The other values identify the exact archive. The manifest and this guide concern the same version of the paper.
- **Reference data.** Some internal lists record a larger historical calculation. An earlier index can mention files deliberately omitted by a source-only driver. Use the indicated driver to select and validate its inputs. Files containing prior numerical outputs serve as comparison data. Finding those outputs in a checkout does not constitute a replay.
- **Fresh numerical work.** Retain the command, exit status, software versions and resulting logs. A reported residual in an intermediate pass must be discharged by the named subsequent test. Compare the final domains and integer bounds, allowing only the timing and path variations specified by each program. Do not combine partial attempts as a fresh run.
- **Formal scope.** A full endpoint replay checks the Lean theorems for $1\le n\le20$ and $n\ge300$. The equivalence and the conditional middle theorem expose further obligations. The intervening mathematical argument uses the external checks listed above.

For a quick orientation, read the first two pages and §9, then run [the 61-point price calculation](docs/example.md). The longer replays are substantial. The historical size-four schedule alone was estimated at roughly 175 CPU hours. Actual wall time depends on the machine and the distribution of cases.
