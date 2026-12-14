# Weighted triples for orders 25 through 30

This directory accompanies the weighted-triples proposition for
\(25\le n\le30\), \(k\ge5\) and \(h\ge6\). Each five-member must
contain a designated point \(c\). Every smaller member must contain
\(c\) and another fixed point \(d\). Neither size class has to occur.
The case \(k=h=5\) requires a separate argument.

Use a shell in this directory and Python 3.11 or newer with its standard
library. All commands work offline. Keep the distributed files unchanged.
The two checks below differ in what they establish.

## Fast arithmetic check

```sh
python3 -IB replay.py
```

The command verifies the files against `SHA256SUMS`, then runs
`audit/review.py`. It checks every recorded input, including candidate
counts, total triple weight, the maximum short allowance, the first
point attaining that maximum, and the requested integer bound. It
checks coverage, the reported results and all final comparisons.
The calculation of the conditional clique bounds is part of the full
replay below.

To count the candidates independently, the reader builds the least
progression of each triple by increasing step. For a six-set without
a four-term progression, the counts of spanned triples by middle
rank are at most \(0,1,2,2,1,0\). Thus at least \(20-6=14\) triples
are unspanned. It suffices to adjoin two points to four-term
progressions and extend only six- and seven-term prefixes with fewer
than fourteen unspanned triples. Appending a larger point preserves
every unspanned triple of the prefix. A crooked larger set contains
a crooked consecutive eight-term window. This gives an independent
check of the size cutoff. For the short allowance the reader uses the
fact that all intervals with the same two prescribed points contain
\(c\). At each positive charge threshold their union is an interval.

| Board | Choices of \((c,p)\) | Largest candidate count |
|---:|---:|---:|
| 25 | 325 | 1,885 |
| 26 | 338 | 2,081 |
| 27 | 378 | 2,321 |
| 28 | 392 | 2,572 |
| 29 | 435 | 2,919 |
| 30 | 450 | 3,182 |

Coordinates start at zero. Reflection restricts \(2c<n\) and every
pivot \(0\le p<n\) is tested. There are 2,318 choices, all using
\(t=4\). Of these, 2,317 use level one and one uses level two.

## Full replay from source

Use a 64-bit Unix-like system with a GCC or Clang C++17 driver and
its undefined-behaviour sanitizer runtime. Supply a new output directory
name starting with a letter or digit and containing only letters,
digits, periods, underscores or hyphens.

```sh
python3 -IB replay.py --replay fresh
```

The compiler defaults to `c++`. To select a driver available on PATH,
append `--compiler clang++` or `--compiler g++`. The replay does the
fast checks, creates the requested directory, compiles the verifier,
runs the six complete boards, and checks the exceptional case again
using a separate Python implementation. Expect several minutes of
single-core computation. The six archived C++ runs together used
about 348 CPU seconds. Hardware and compiler options affect the time.

The compilation and board invocations for the default names are

```sh
c++ -std=c++17 -O3 -UNDEBUG -fsanitize=undefined -fno-sanitize-recover=all src/ledger.cpp -o fresh/ledger
for n in 25 26 27 28 29 30
do
    fresh/ledger "$n" || exit 1
done
```

These lines show the underlying calls. Running the replay command
once is sufficient. Compile only `src/ledger.cpp`. Its quoted includes
supply the remaining translation unit in this order.

| File | Relevant work |
|---|---|
| `ledger.cpp` | Forms, translations, ordering, short allowance, test indices and strict comparison |
| `lavender.cpp` | Twenty allocation evaluations and conditional grid maxima |
| `thicket.cpp` | Outer clique choice, pruning and the second and third choices |
| `cones.cpp` | Two-member grid recurrence and greedy independent classes |
| `foliage.cpp` | Bitset storage |
| `shrink.cpp` | Fixed prices and one-member grid recurrence |
| `forest.cpp` | Grid allocation, progression test and short charges |
| `forest.h` | Initialization for each candidate pair |

The entry from the ledger is `pricedreg`, which calls `seek` and, when
needed, `twice`. Each regular grid is maximized over closed collections
of intervals. Each positive crooked deficit contributes to a clique
weight. The last selected vertex, and then earlier compatible choices,
restrict which regular cells can earn a reward. The regular bound is
floored after adding the step maxima in sixteenths.

## Independent exceptional replay

The full command includes the following independent calculation. It
can also be run separately after the fast check.

```sh
python3 -IB audit/check_level.py --refine
```

For \((n,c,p)=(30,13,13)\), `audit/special.py` builds the allocation
and uses a forward dynamic program on interval endpoints. The best
unconditioned sum is 43,200 sixteenths, first reached at the eleventh
evaluation. The 3,113 candidates have 3,520,822 compatibility edges.
The independent checker builds edges by partitioning incidence columns
according to the exact intersection, then checks conditional clique
bounds with a fixed target of 4,404. Require a zero exit and the line

```text
tested branches passed in range 0 3113 stride 1
```

Using a proper subrange, increasing the stride, or omitting
`--refine` gives only a diagnostic. The level-two record is

```text
TEST 30 13 13 4 2 3113 5582 1177 9 4404 4404 0
```

The board weight is 13,066. The maximum short allowance is 1,177,
first attained at \(d=9\). The reported upper bound on \(W+R\) is
4,404. Thus the total is at most \(18,647=42\cdot444-1\).

## Reading the numerical records

The six files in `expected` contain only the numerical output, with
the final CPU-time field removed from each `ROW`. The replay checks
all remaining bytes, including order, against a new execution.

- `FORMS` gives the board, set size, normalized subsets tested including
  progressions, minimum crooked unspanned count capped at 14, and
  retained translated sets.
- `TEST` gives \(n,c,p,t\), level, candidate count, cap,
  short allowance, maximizing \(d\), request, upper bound and slack.
  The cap is \(42(B(n)+1)-U\) and the request subtracts the short
  allowance and one more unit. The running maximum starts at least at
  the request. Zero printed slack therefore gives a strict one-unit
  exclusion and does not determine the actual optimum.
- `ROW` gives the board, root, cumulative test count and failures for
  that root. `PASS` gives the board, total test count and failures.

## Recording a reproducible build

The earlier numerical outputs have no authenticated link to a particular
compiler invocation or executable. The supplied checksums identify the
distributed texts. A fresh replay creates a new chain of evidence for
those texts.

The full command checks each exit and compares each normalized ledger
to its reference. It records the manifest digest, compiler and interpreter
identifiers, build flags, executable digest, arguments, numerical output
digests and independent exceptional output digest in
`fresh/provenance.json` after all checks succeed. Retain that file, the
unchanged manifest and sources, the compiler environment, the built
verifier and the fresh outputs together for audit. The final success
line is `Full numerical replay and independent exception check passed`.
A partial directory or a failed comparison establishes no completed
replay. Use a different fresh directory name for any retry.
