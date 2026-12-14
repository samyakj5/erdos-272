# Offline verification of the four-point calculation

Begin with this guide. The original indexed READMEs and run examples are retained to preserve their checksums. Their unguarded launch instructions predate a correction for job 04180. Use the guarded commands below.

This calculation concerns second avoidance size four on boards 22 through 299. The manuscript gives the mathematical bounds used for pruning. Of 130,521 board, largest avoidance size and witness case combinations, this packet directly checks 11,904. The other 56,172 and 62,445 depend respectively on the high-avoidance result and the preliminary pair bound, identified in the manuscript as `lg:high` and `prop:pairs-pre`. Both need separate verification.

Use an isolated writable copy on a case-sensitive filesystem supporting hard links. Use a single Python 3.11 or later interpreter with assertions enabled throughout. The fast checks require only the standard library. Full execution also needs a C++17 toolchain with `g++`, `c++` and a POSIX shell on x86-64 Linux. Keep the Python environment clean, including the user site and Python path. No library installation, remote service or network call is part of the calculation. The indexed wrappers also contain Apple Silicon LLVM support. The additional orchestration here has not been tested end to end on either platform.

## Fast review

From the package root check the top-level SHA-256 list with an available checksum utility. On Linux use the following.

~~~sh
set -eu
sha256sum -c SHA256SUMS
cd agents/structure/four_packet
python3 -IBu fresh4.py fast
~~~

The top-level list covers this guide, the additional drivers and the six indexed lists. The wrapper checks all six lists and the guarded source transformation. It runs `review4.py`, which checks recorded results, rebuilds the plan, independently enumerates coverage sets and checks several smaller recurrences. It also recomputes the extra ordinary-interval inequalities. The wrapper checks all seven progress counts and the nonnegative final minimum against an independent reconstruction of the price domain.

The 6,287 recorded logs in `receipts.sha256` are inputs to coverage and comparison. They do not count as newly executed jobs. Where applicable a separate Python check of a selected common-subdivision board can be run with `python3 -IBu review4.py --pure 120:120`. The full optional comparison spans 70 through 181 and may take considerably longer.

## Full calculation from scratch

From the same packet directory, start with the original source files and no compiled objects, pending files, result directories or competing dispatchers. Choose a worker count appropriate to the machine. The historical schedule sums to approximately 175 CPU hours. The realized cost depends on hardware and compiler.

~~~sh
python3 -IBu fresh4.py run --workers 4
~~~

This runs the fast review, compiles and checks the imports, records the compiled object hashes, emits the third-edition plan, and checks its route coverage. It creates separate `fresh4`, `guard04180-stage` and `fresh4-traces` directories. The only job installed before the main dispatch is the guarded calculation described below. The ordinary third-edition runner must report 9,813 new successes and exactly one resume. A separate unfiltered third-edition audit must report 9,814 successes with no missing jobs. The wrapper verifies the stage link, complete launch and completion events, branch-specific retained counts, the 15 singleton closures on board 61, and the supplementary transcript. It writes `fresh4-traces/index.tsv` with the SHA-256 of each final log. Save the digest printed at the end.

To recheck a completed run use the following in the same location with the same interpreter and build.

~~~sh
python3 -IBu fresh4.py audit
~~~

A checksum mismatch, an incomplete transcript, an unexpected existing result, an unresolved cell or a nonzero exit requires investigation. Preserve all files. An arithmetic implementation using another valid order may disagree on a retained counter. That is reason to examine the discrepancy before accepting a result. The wrapper deliberately requires an empty destination for a new run. The audit action requires a completed run with its original index. It never resumes a computation. Historical hashes and completion lines alone cannot authenticate a process or establish the pruning lemmas.

### Why job 04180 starts first

The old projection test in `range390.py` uses the strict inequality \(3o<n\). Its helper requires \(o<\lfloor(n-o)/2\rfloor\), equivalent over the integers to \(3o+1<n\). With \(n=31,o=10\), the earlier condition holds but the helper's condition fails. The guarded driver suppresses this shortcut in the equality case and continues with the existing witness checks. Only job 04180 hits this boundary in the plan.

The wrapper runs `guard04180.py run --schedulers-idle --install-after-run` with the indicated stage and main directories before any other worker starts. The guarded source is compiled in memory from the indexed Python driver. Both source hashes are fixed. All eleven arms are recalculated and must agree with their recorded counters. The script installs the fresh result using a non-overwriting hard link, then verifies the source, compiled library, record and link. Keep the stage and its locally generated metadata private and intact.

### Supplemental ordinary-interval inequality

In the notation of the manuscript's simultaneous prices, take gap \(g\), clipping level \(t\) and \(R=n-1-g\). The ordinary prefix uses \(0\le z'\le R\). A registered ordinary union forces the full divisor set. For its actual length \(m\), the two valid upper bounds on the payment allow the trial
\[
z'=\max(z_0,n-2-b_0-P_{t,g}(m)).
\]
Here \(z_0\le R\) counts exterior positions and \(P_{t,g}(m)\ge0\) is the suffix maximum of the fixed-gap bound. Thus one must also check the integral trials from \(R+1\) through \(n-2-b_0\) when this interval is nonempty. Beyond \(R\) the exterior prefix restrictions do not bind, since even the two full extensions have at most \(R\) exterior terms together. For step one use the largest feasible ordinary length under the suffix test. For the other steps use the full step width. Counting starts at length \(s\) gives \(\min(s-u,m+1-s)\) for a step with anchor distance \(u\) in step units and available width \(m\).

The extra rows must satisfy the very same through and off price bounds as the original optimization. `grid70audit.py` re-extracts each rounded integer vector with denominator 100,000 from the indexed price generator. It checks these extra inequalities by subtracting the vector charge from the existing allowance plus the certified saving. If every difference is nonnegative, enlarging the profile set changes neither maximum. This uses no assumption of numerical optimality. Without a registered ordinary union the original range suffices.

The independent count in `checkgrid70.py` uses \(b_0=g-1-\delta\) for the full divisor set. For each divisor \(d>1\) of \(g\) put \(r=\min(2t,\lfloor R/d\rfloor)\). The corresponding contribution to \(\delta\) is \((\omega(d)-1)r\), with an additional \(\lfloor r/2\rfloor\) when \(t=2\) and \(g/d\) is even. Indeed, there are \(\omega(d)\) prime extensions and the two clipped lists have \(r\) coprime entries unless second positions lose coprimality. In the latter case concentrating as many entries as possible in pairs loses \(\lfloor r/2\rfloor\). Thus exactly \(\delta\) extra values of \(z'\) occur. When \(\delta>0\), the independent count checks \(\delta-1\le R\) and \(g\ge2\), so the width \(g+1\) supplies positive ordinary capacity and passes the suffix test even on the first extra row. Across 1,380 vectors both sides contribute 171,344 additional integer inequalities. Require a nonnegative minimum slack. The recorded minimum of 61,332 is a comparison value.

### Separate offline audit of existing results

A reviewer with a separate completed result directory and trusted provenance can check the receipt contents without rebuilding. Use the same packet directory as above. Set `RESULTS` to the actual directory and capture stdout alone in a new file. Place `audit` immediately after `edition3.py`, since the supplementary check uses the first positional command. The following is a separate route for reviewing existing results and does not replace a fresh calculation.

~~~sh
set -eu
set -C
python3 -IBu edition3.py audit --out "$RESULTS" > edition3-audit.out
python3 -IBu checkgrid70.py edition3-audit.out
~~~

For an original mixed-run result with the corresponding trusted live index transcript, set `LIVE_INDEX` to that transcript and also run the following.

~~~sh
python3 -IBu strict4.py --verify-index "$LIVE_INDEX" --results "$RESULTS" --audit edition3-audit.out
~~~

This last check binds each copied result to its previously recorded digest. The mixed-run stage logs, machines, original-edition checkouts and the live index are outside the portable source packet. This command cannot supply missing provenance. The independent fresh run uses its own `fresh4.py audit` and index format. If several price-generating interpreters or hosts were used, each must separately execute `python3 -IBu grid70audit.py` against its corresponding prices and meet the same counts and sign test.
