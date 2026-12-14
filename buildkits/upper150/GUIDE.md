# Integer checks on boards 150 through 299

This supplement concerns the provisional proof for families with no common point. Assume the preliminary reductions in the pairs chapter, including the first minimum at most one plus half the board size rounded down. The covered second minima start at four. The arguments for smaller second minima, the common-point result and the reduction to these inequalities are separate. The programs check integer inequalities and memberships in finite schedules. Their conclusions depend on the mathematical bounds in the manuscript.

Use a 64-bit Unix-like host with CPython 3.11 or later, assertions enabled, and 64-bit Go 1.21 or later already installed. Run the commands from the directory containing this guide. The Python calculations use only the standard library. The Go programs use the standard library and a writable temporary directory and local build cache. The driver disables module downloads and automatic toolchain upgrades. Preserve the directories as supplied. Several historical modules of the same name implement different estimates. Each driver starts its solvers in separate interpreters with a defined search path.

## Quick checks

```sh
python3 -IB check.py
python3 -IB gaps.py
python3 -IB proof/large/minima/scalar/fee.py
```

The first command validates SHA-256 file identities, the selected witnesses, all the indicated geometric receipt ranges, the arithmetic of the boundary tables and the recorded counts. It does not repeat the inequalities that produced the receipts. The second computes the printed gap payments at thresholds 11, 12 and 13 and checks 104 mixed and 3,850 integral-pair configurations using least progressions. The third calculates the height-two fee on 299 positions. Its maximum is seven and the largest three entries when each gap occurs twice sum to 21.

## Replay

```sh
python3 -IBu replay.py all
```

The seven phases can instead be invoked separately by replacing `all` with a phase name below. Each invocation starts with the quick identity and receipt checks. A failed assertion, changed mandatory transcript, unresolved target or unfinished worker requires investigation. Keep the complete output and the exit status. The large interval searches can take substantial time. No wall-clock limit is used to certify a result. Two optional provenance checks are described below.

Here D denotes `independent/assembled150`. Under D the directories `pairs`, `structure` and `algebra` contain the original arithmetic and geometric programs. The direct calculations are under `proof/large`.

| Phase | What is recomputed |
|---|---|
| `tables` | The endpoint table, local prices, active-label exceptions, and preliminary second-minimum exclusions |
| `high` | The two preliminary descents above the first-minimum cutoffs and the remaining high boards starting at 210 |
| `contacts` | The seven regenerated Python inputs and both Go contact programs for 150 through 209 |
| `special` | The zero-target lists and special cases at thresholds eleven and twelve |
| `small` | The direct calculations for second minima four, five and six, and the historical size-five comparison |
| `early` | The 2,896 selected geometric intervals on 150 through 257 |
| `late` | The remaining 4,216 grouped choices on 258 through 299 |

### Tables and large first minima

The Go program `proof/large/high/window.go` evaluates the endpoint expression through width 315. Compare the last column in `window.log` with the allowances in D's `pairs/medium-steps.log` at scale 120. The first ten widths suffice. The earlier calculation producing all fourteen widths can be checked separately with `python3 -IBu replay.py original_table`.

The program `proof/large/high/prices.py` and D's `pairs/strong.py` and `pairs/nextcheck.py` check the high rates and the second-threshold cuts. The latter two files provide the four exclusions starting at 12, 13, 14 and 15 on the successive ranges ending at 157, 198, 244 and 299. Some historical loops go beyond the last required board. In particular the two split drivers use the cut at 14 through 244 and 15 thereafter. The lower local prices use `algebra/audit_prices.py`, `active.py`, `prices3.py`, `audit63.py`, `auditTail10.py`, `exact5.py` and the structure audits listed in `replay.py`. Diagnostic sets can be printed in different orders. Assertions check the bounds during enumeration. The exception counts at rate 99 include the allowed partial active set.

For first minima at least 16, `proof/large/high/descents.py` checks 12,225 and 1,641 pairs in two descents with 151 common entries. The remaining 985 pairs split into 650 pressure cases and 335 cases in `proof/large/high/short.py`. The integer 40 in the pressure command is a deficit bin length. The five upper endpoints for the first minimum are 31, 29, 25, 24 and 22. The union has 14,700 pairs.

The contact phase calls D's `review/band150/structural.py`. It reconstructs the Python input for each of seven jobs, builds local Go executables in a temporary directory, compares each output with its recorded transcript and prints the input digests. The driver also compares those digests with `structural.log`. The pressure calculation has 23,531 boxes. The other six calculations have 20,182 boxes. They account for 229 scheduled pairs, of which 176 produce contact groups. The other pairs are discharged by the Python inequalities. One may independently instrument the pressure solver with `python3 -IBu replay.py audit`. This repeats the pressure computation and evaluates its accepted terminal inequalities using `proof/large/high/audit.go`. The recorded total is 58,431 successful terminals.

### Middle first minima and small second minima

For the last three middle rows of the large-first-minimum table and the block at eleven, the `special` phase requires empty standard output and the expected complete diagnostics from `dualcost.py`, `split13.py`, `split14.py` and `block11.py`. The historical split14 schedule includes 30 cases at sixteen already covered by the short descent. The 384 required pairs at first minima 12 through 15 include the preceding six contact generators. The remaining cases at equal thresholds are checked by `eleven.py` on 169 through 186 and `twelve.py` on 210 through 257. Their matching and packing routines live alongside them.

For second minimum four use `proof/large/minima/window/fourhigh.py` through 181 and `agents/structure/four_packet/short.py` thereafter. For five and six use `proof/large/minima/window/highwindow.py` through 199 and `proof/large/minima/scalar/scalar.py` thereafter. The first of these imports routines from `agents/algebra/check42`, `agents/structure`, and `independent/next279/vault`. Do not merge this source tree with D. The corresponding counts are 1,950 window tests and 9,294 boxes, then 1,732 triples and 10,392 scalar cases. The archived `sixhigh.py` and `lowfive.py` are also rerun for comparison on 210 through 243. The scalar argument covers the needed range independently.

### Geometric intervals

| Boards | Required choices | Recorded boxes |
|---|---:|---:|
| 150–257 | 9,414 | 7,257,176 |
| 258–269 | 1,296 | 2,195,210 |
| 270–279 | 1,080 | 1,336,042 |
| 280–299 | 1,840 | 2,478,228 |

D's `review/band150/selected.log` fixes the intervals to recompute. The original 426 records contain both successful and unsuccessful trials. Only successful selected intervals are used. They expand to 9,582 distinct choices, including 168 additional choices for second minimum four, first minimum four through eleven and all three alternatives on 182 through 188. The 9,414 required choices exclude that overlap. The recorded box total includes the complete intervals. A directory called `remote` contains historical numerical text only. For a single interval use the one-based index in the schedule, for example

```sh
python3 -IB independent/assembled150/review/band150/recheck.py --line 1
```

The full phase calls the same script with `--all`. It uses the pure Python methods selected in `normalize`. No native acceleration switches are required or supplied. This recomputes sufficient bounds for the assigned intervals. It need not reproduce the path by which the historical runs found them.

On 258 through 299 the last two alternative types are grouped. The `late_jobs` iterator in `replay.py` gives the exact 34 trials through 279 and the three certificate scripts thereafter. The exceptional bridge is the single call on 265 with second minimum 13 or 14. The driver checks every fresh trial, including programs which can print failures without changing their exit status. It expands all fresh ranges and requires each assigned choice exactly once. Only the archived figures are fixed in the table. The number of boxes in a fresh proof may vary.

## Provenance limits

The checksums identify the supplied files at assembly. They do not establish the origin of older results. Historical logs alone neither authenticate all original sources and compiler options nor record every intermediate inequality. Some geometric records came from accelerated implementations. The prescribed replay uses the plain Python calculations and does not attempt to reproduce those historical executables. Accelerator switches, exploratory debug entry points, historical sample inputs and unselected search commands are outside this supplement. A replay establishes only what was actually checked. The proof still requires verification of the mathematical reduction, estimates, and other board ranges.

## Packing checks at equal thresholds

In the special phase, the driver at eleven uses 582 initial blocks and the driver at twelve uses 2,672 initial blocks. The counts after subdivision, ordered by widths 1, 2, 5 and the threshold, are (27, 146, 189, 822) and (193, 329, 342, 3154) respectively. The totals count split parents once. The calculation uses weighted disjoint intervals for excess multiplicity, a separate bound for the case of an additional witness, and a bound on supporters per colour for doubled representatives only. The replay checks the complete ordered table against the corresponding newly calculated outputs.
