# High minimum avoiding sizes on 70–149 positions

This package checks the numerical part of the argument for boards with
\(70\le n\le149\), \(11\le h\le1+\lfloor n/2\rfloor\) and
\(4\le k\le h\). Here \(h,k\) are the two largest minimum avoiding
sizes, including ties. There are 115,440 triples in this domain before
the preliminary exclusions. The accompanying manuscript explains the
reductions, the inequalities used by the programs, and the separate
treatment of smaller thresholds. Verification here remains conditional
on those arguments.

Run the commands below from the directory containing this guide. Use a
64-bit Unix-like system, Python 3.11 or later with assertions enabled,
and for the full computation Go 1.21 or later, installed locally. The
programs need only the standard libraries. The driver disables Go module
and toolchain downloads, runs the Go decisions on one thread, and starts
each numerical stage in a fresh process.

## Fast arithmetic and source checks

    python3 -IB verify.py

This verifies every entry of `SHA256SUMS`, checks the 56-stage schedule
against the expected file list, and recalculates all 199 cells of the
four direct ranges by integer enumeration. The maxima of the three
bounds on the excess over the target are as follows.

| n | h | P | w | Ordinary deficit | I | II | III |
|---|---|---|---|---|---|---|---|
| 82 | 11 | 4 | 80 | 403–444 | −74 | −99 | −14 |
| 82 | 11 | 4 | 81 | 410–438 | −73 | −96 | −12 |
| 82 | 12 | 0 | 82 | 389–408 | −170 | −224 | −160 |
| 85 | 11 | 0 | 84 | 335–442 | −119 | −175 | −107 |

The short command needs no Go installation. It does not run the contact
optimizations. To list each numerical stage with its input, output and
expected exit status, use

    python3 -IB verify.py --plan

To run the additional local charge calculations alone, use

    python3 -IB verify.py --prices

These tests repeat the half-grid enumeration in `strong.verify_prices`
with the preliminary size-12 rate of 78 and the active-label and
exceptional-shape calculations in `audit_prices.py`, `active.py`,
`prices3.py`, `audit99.py` and `audit120.py`. The latter two use the
higher single-threshold rates of 99 and 120 at sizes 12 and 13.

## Complete replay from source

    python3 -IB verify.py --full --keep replay

Choose a new output directory. Omitting `--keep replay` uses temporary
storage removed on exit. Allow tens of minutes for this single-process
schedule and additional time for a cold Go build cache. The retained
numerical outputs occupy about 24 MB. The driver runs the fast and local
checks first, regenerates `medium-steps.log` from `medium-steps.go`,
then executes the 56 stages in order using only the new outputs.
It checks each output against the corresponding entry in
`EXPECTED.sha256` before passing it to a later stage. It also checks
the three projections from `hi89.res` and the identity between
`fixB.in` and `clearB.in`. The expected final line is

    Matched all 83 generated files and completed the linkage checks.

A status of one at an intermediate Go stage is expected only for a
completed pass with residual boxes, indicated in the stage list. Every
such output must still agree in full. A hash mismatch, unexpected status
or assertion failure requires investigation. A failed trial may leave a
box for a later optimization. A successful bound uses the multipliers
actually found and needs no assumption that the search converges.

## Stage map

The original numerical drivers are in `agents/structure`.
`agents/algebra/check42/highplay.py` gives the ordered stage definitions.
Use the top-level `verify.py` to start from an empty output directory,
since the older driver run directly expects intermediate files already
present.

| Stages | Scope | Principal checks |
|---|---|---|
| 1–4 | All ranges | Generate `boost`, `boost119`, `stage119` and `tail119` tables. |
| 5–11 | 70–79 | Exclude \(k\ge12\), run `over79` for \(k=7,\dots,11\), and check the smaller \(k\) at \(h\ge23\) through `heron79`. |
| 12–17 | 70–79 | Check \(11\le h\le22\) through `canal79` and `summit79`. The final restart has two boxes at \((n,k,h)=(73,4,11)\). |
| 18–21 | 80–119 | Run the second threshold descent, `over119` and the \(h\ge23\) tests. |
| 22–29 | 80–119 | Generate the initial and refined inputs in `independent/vault119`. Treat 113 separately in `agents/algebra/check42` with all seven orientations and deficits 945–947. |
| 30–37 | 80–99 | Pass the failures from the initial input through the orientation tests. The width refinement closes 90–99. |
| 38–53 | 80–89 | Refine the three groups at exact width. The direct calculation covers the 106 and 63 omitted cells. Two final multiplier runs treat the last 17 boxes. |
| 54–56 | 120–149 | Check the preliminary thresholds including 1,140 pairs with \(h\ge31\), then apply `gate149` and `pivot` to the remaining range with 3,234 contact tests. |

The recorded check counts include redundant work at \(k=3\). In
particular all 2,058 boxes of `hi79.in` have \(k=3\). These remain in
the schedule to reproduce the intermediate counts.

The functions in `agents/algebra/newprice.py` are a source extract.
The three pricing functions and their table of rates are unchanged.
The extract imports the standard binomial coefficient and cache decorator
directly, omitting an unrelated exploratory driver and its imports.
`independent/vault119/refine.py` specializes the included
`orbit119.py` source for the second pass. Keep the relative layout and
source formatting intact. The expected digests describe the recorded
calculations. They do not replace a fresh replay or the mathematical
justification of any formula.

Corrected edition. In residual.data the comparability test for lcm(e,j)>e is e%j != 0. All output hashes and comparison tests are retained.
