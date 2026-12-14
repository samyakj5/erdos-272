# Size-five calculations

These checks concern the short or split branch and its complement for
\(k=5\). The combined ledger covers \(h=5\) on boards 25 through 30 and
the indicated branches for \(h\ge5\) on boards 31 through 59. Proof of
the reductions, the validity of the native bounds and the higher
threshold calculations remain separate requirements. Other branches
and board sizes have their own evidence.

Use Linux, Python 3.11 or later with assertions enabled and a filesystem
allowing colons in file names. Run commands from this directory. The
arithmetic check needs only the standard library. The optional file
integrity check uses GNU Coreutils.

## Arithmetic and coverage

```sh
sha256sum -c SHA256SUMS --quiet
python3 -IBu ledger5.py
python3 -IBu ledger5.py --tasks
```

The digest check compares the supplied files with the package manifest.
The ledger checks the selected receipts against the input
ranges, checks charge and slack arithmetic on recorded rows, recomputes
the fee table on 356 divisor ideals, checks 42 positive Penthouse
endpoint margins, and prints the assignment of strata to calculations.
The final command lists the 1,106 initial or complementary tasks and
935 article tasks. It performs no numerical search. Article tasks can
also be audited alone with `python3 -IBu article/replay.py`.

The pivot in a task is numbered from zero and satisfies \(0\le2p<n\).
Each of the twelve small-board tasks contains all pivots of its board.
The other tasks each cover a single pivot. In stage B the same input
may use D after an inconclusive B test. The archived replacement is
\((n,H,p)=(51,8,25)\).

| Calculation | Inputs after reflection | Pivots | Rectangle trials |
|---|---|---:|---:|
| Initial and refined short or split | 25–49, \(h=5\) | 469 | 476,027 |
| Small-board sweep | 25–36 | 186 | separate tests |
| Twin | 36–49, \(h=5\) | 301 | 37,696 |
| Plain B | 37–49, original ceilings | 283 | 48,516 |
| Plain C | 40 and 42, \(H=7\) | 41 | 9,344 |
| A | 50–59, \(H=8\) | 275 | 18,950 |
| B with D | 50–52, \(H=8\) and 53–59, \(H=9\) | 275 | 44,890 |
| L | 31–33, \(H=6\), 34–42, \(H=7\), 43–49, \(H=8\) | 385 | 157,975 |

For the first row, `fivestack.json` selects one accepted log per pivot
and records its SHA-256 digest. The selector 13 in the filename means
the joint short and split test with \(h=k=5\). Use `five/verify.py`
for 452 initial selections and `willow5/verify.py` for the remaining
12, 4 and 1 in the three refined groups. The numerical files exclude
failed runs and duplicate successes.

The complementary checks in `fiveb` use `sweep429.py` on 25–35,
`sweep411.py` at 36, `soft437.py` for twin and `soft427.py` for plain.
The original plain task list uses ceiling 6 on 37–40 and 42 and 7
elsewhere in 37–49. On 40 and 42 the ledger **requires the 41 additional
ceiling-7 pivots** under `results/plainFiveC`. The task generator in
`soft427.py` alone omits these. For L the lower threshold is 6. The
upper threshold in A and B covers values starting at 5.

The archived checks retain only the initial values, periodic trial
records and final counts for the rectangle searches. A successful
arithmetic check cannot certify the unrecorded trials or establish
which executables produced the logs. Source fingerprints printed by
the article reader describe the Linux sources here. Machine-specific
loader and interpreter paths were removed and the receipt readers
were separated from run scheduling.

## Full replay

Use a fresh writable copy of the source tree. The builds require a
C++17 compiler named `c++`, support for shared objects, GNU-style
builtins, the undefined behavior sanitizer runtime, and a POSIX shell.
The replay writes shared libraries beside the sources and runs serially.
The full calculation can take many hours. Use a fresh output name for
each attempt. With the companion Portico and Penthouse package at
`../porticoKit`, run the endpoint computation there first.

```sh
set -e
mkdir endpoint-check
python3 -IBu ../porticoKit/mid56/agents/algebra/check42/penthouse5.py > endpoint-check/penthouse5.log
python3 -IBu ledger5.py --run new-run --penthouse endpoint-check/penthouse5.log
python3 -IBu ledger5.py --audit new-run --penthouse endpoint-check/penthouse5.log
```

The `--run` command builds all seven source directories and runs
each selected input. The final command repeats only the arithmetic
checks on those new receipts. The optional `--penthouse` argument
overrides the bundled endpoint log. To reproduce the full high-threshold
proof, also follow the companion guide for Portico and the Penthouse
support and label checks. The ledger only assigns the Portico ranges.

For a separate fresh run of the lower and upper article stages use

```sh
python3 -IBu article/replay.py --run --jobs 1 --receipts article-run
```

Check all totals above and the minimum initial margins 58, 69 and 29
for A, B with D, and L. The final number of a timed log row is elapsed
time and can vary across reruns. A failed, interrupted or partial
calculation leaves that input unresolved.
