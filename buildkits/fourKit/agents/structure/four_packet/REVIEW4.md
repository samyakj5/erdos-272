# Independent checks for second avoidance size four

Use this add-on with the original third-edition archive. Its SHA-256 is
`0365b6b33e3dbfc7cc7bc9e9c59106d90683d5515af408593fbcf782804d3536`.
Both archives use the same extraction root. None of the files in the
add-on replaces an original file. No network or temporary cloud capacity
is needed. Use a fresh directory and an installed Python 3.10 or later.

~~~sh
mkdir review-four
tar -xzf four-private-v3.tar.gz -C review-four
tar -xzf four-review-v3.tar.gz -C review-four
cd review-four/agents/structure/four_packet
python3 -IBu review4.py
~~~

The default command checks the archived receipts and the indexed plan.
It also repeats the independent direct calculations below and the
required 171,344 supplementary inequalities. Its result concerns the
retained records. Fresh arithmetic needs an additional command.

For a **full replay**, choose a new results path and a worker count
suitable for the available machine. The example uses eight workers.
This runs all the default checks, builds the native arithmetic and
replays the entire plan. It requires an installed C++17 compiler on
Linux, or the Apple Silicon setup described in START_HERE.md and
README.md. See those files for the individual stage commands. The
full plan is substantial, with 175 historical CPU hours before
accounting for processor differences and compiler optimizations.

~~~sh
python3 -IBu review4.py --fresh fresh4 --workers 8
~~~

On interruption, repeating this command reuses validated completed
logs. To check a completed results directory, run the following.

~~~sh
python3 -IBu review4.py --audit fresh4
~~~

The original plan has 9,814 indexed jobs. An unfiltered successful
audit is required for a claim of full arithmetic replay. For a run
distributed between machines, perform the supplementary check with
every price-generating interpreter, as specified in START_HERE.md.
None of the optional scheduling, processor-specific, sparse-mask
or caching changes used during development is required.

## What is checked

* `audit_routes4.py` builds the set of triples (board size, largest
  avoidance size, witness case) directly, then checks the given
  enumeration against the partition. Independently generated
  progression lists and interval counts determine which hull and
  arm placements require explicit searches. The expected totals
  include 334,832 center placements, 242 placements divided into
  372 binary-prefix jobs, 18,192 individual placements in 1,997
  axis groups, and 9,219 arms. The script imports none of the original
  coverage routines.
* `audit_small4.py` checks private triples and rooted exceptions
  by iterating all 16,384 subsets of a 15-point board which contain
  the left endpoint. Translation covers the other nonempty subsets.
  It compares the registration dynamic program with direct enumeration
  through grid length ten, testing 584,322 ideal scores in 1,155
  parameter configurations. It checks the prime overlap coefficients
  and the residue lifts through board size 69.
* `audit_onion4.py` encodes the small no-partial condition as a
  forbidden-triple hypergraph. The maximum admissible size in the
  170-vertex case is 28. It also checks the 100,944 normalized
  seven-point crooked placements used here, and the two smallest
  prime overlap estimates.
* `common_python4.py` optionally repeats the common subdivisions using
  Python integer routines. For example, `python3 -IBu review4.py
  --pure 120:181` adds this check for the indicated inclusive range.
  The entire supported range is 70 through 181. The smallest boards
  can take considerably longer. This check reuses the mathematical
  case split and compares the resulting path histograms with those
  in the archived records.

The small-domain checks test implementations and boundary cases.
They do not themselves show correctness outside their enumerated
domains. The proof of the general inequalities is in the manuscript.

## Companion results

The manuscript cases are indexed by the largest avoidance size
h and the three mutually exclusive witness cases at second avoidance
size four. With no common point, h is between 4 and n minus 1.
The direct checks and the two named companion propositions have
the following disjoint scopes.

| Board sizes | Direct records | lg:high | prop:pairs-pre | Total |
| --- | ---: | ---: | ---: | ---: |
| 22–149 | 7,656 | 10,920 | 12,720 | 31,296 |
| 22–299 | 11,904 | 56,172 | 62,445 | 130,521 |

Through 69 all h are covered directly. From 70 onward,
`prop:pairs-pre` excludes h greater than one plus the integer part of
n/2. Up to that limit, `lg:high` applies from h equal to 11, 12, 13,
16 respectively on board ranges 70–149, 150–209, 210–257, 258–299.
The add-on checks the assignment to these propositions. Their own
arithmetic, and the general lemmas cited in the size-four proof, are
separate dependencies.
