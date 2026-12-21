# Families with arithmetic progression intersections

**Samyak Jain** · University of Illinois Urbana-Champaign · December 2026

**Erdős #272 · Preprint for review.** The manuscript presents a computer-assisted proof for every positive integer. All 19 groups of the [internal replay](docs/status.md) and all [five public numerical audits](docs/numerical-ci.md#saved-audit-results) passed. Independent review of the middle range remains open, including the written bounds connecting families to the calculations.

[19-page guide](paper/guide/Erdos-272-guide.pdf) · [525-page preprint](paper/Erdos-272.pdf) · [Paper, code and six archives](https://github.com/samyakj5/erdos-272/releases/tag/v3.7.2) · [LaTeX](paper/tex/main.tex) · [Verification guide](REPLAY.md) · [Lean statements](docs/bridge.md) · [Further Lean results](extensions/README.md)

For a positive integer $n$, let $t(n)$ be the largest number of distinct subsets of $\{1,\ldots,n\}$ such that the intersection of each pair of distinct members is a nonempty arithmetic progression. A singleton counts as a progression.

Theorem 1.1 asserts the exact maximum

$$t(n)=\binom n2+\left\lceil\frac n4\right\rceil \qquad(n\ge 1).$$

This is the value attained by Szabó's construction. The result addresses [Erdős problem 272](https://www.erdosproblems.com/272) and the conjecture in [Yang's paper](https://arxiv.org/abs/2607.23004). The theorem concerns the maximum size. It makes no assertion that every extremal family has a common point.

[Why the cases cover every family](docs/coverage.md) · [Public numerical runs](docs/numerical-ci.md) · [Internal replay logs](docs/logs/README.md) · [Endpoint axiom report](docs/axioms.md) · [Public Lean checks](docs/endpoint-ci.md)

The [linear-error theorem](https://github.com/samyakj5/erdos-272/actions/runs/49543497638/job/152538632778) passed a public build from source and a fresh Lean kernel replay on 15 December 2026. It establishes $t(n)=n^2/2+O(n)$ without using the middle-range computations.

The [public endpoint check](https://github.com/samyakj5/erdos-272/actions/runs/49595510452/job/152817911584) passed the same day. It built all 9,277 modules from source and checked the exact formula for $1\le n\le20$ and $n\ge300$. The [Lean output](docs/ci-endpoints/PrintEndpoints.txt) gives the statements and their axiom dependencies.

The [split Lean replay](docs/inputs-ci.md#public-result) passed for the preliminary bounds and case selection on $22\le n\le299$. It verifies where a hypothetical counterexample must appear. Ruling out those cases still requires the written estimates and the numerical evidence.

## Checking the numerical evidence

The [public record](docs/numerical-ci.md#saved-audit-results) includes the certificate at 21 and the longer calculations for 22–299. To check the saved outputs against their hashes and the original logs, run these commands from a checkout with Python 3.11 or later.

```sh
python3 -ISB examples/check_numerical_ci.py
python3 -ISB examples/compare_numerical_ci.py
```

The commands read the saved outputs without rerunning the solvers. See the [verification guide](REPLAY.md) for a fresh computation and the [coverage argument](docs/coverage.md) for the mathematical reduction.

## Reading the proof

The [short guide](paper/guide/Erdos-272-guide.pdf) gives the construction and proves the upper bound for families with a common point. Sections 4–8 explain how the proof handles the remaining families. Section 9 assembles the ranges and cites the finite comparisons in the full preprint. The [guide’s LaTeX source](paper/guide/tex/main.tex) builds with pdfLaTeX.

To check the counts in Section 9 and the estimate for equal minima of three on 94–299, run

```bash
python3 -ISB examples/partition.py
```

This short [script](examples/partition.py) needs only Python. It checks the parameter ranges. The proofs of the bounds within each range require the arguments and calculations below.

## Proof and verification

The argument uses three kinds of evidence.

| Range | Where to read | What to check |
| --- | --- | --- |
| $1\le n\le20$ and $n\ge300$ | §3, Proposition 3.1 | [Lean sources and statement bridge](docs/lean.md) |
| $n=21$ | §4, Proposition 4.1 | [Clique cover and branch certificates](docs/small.md) |
| $22\le n\le299$ | §§5–9, especially Proposition 9.1 on p. 456, and Appendices A–C | [Counting arguments and finite comparisons](REPLAY.md) |

Section 9 shows how a hypothetical counterexample enters the finite comparisons. The [Lean supplement](buildkits/Lean/supplement/Lean272.lean) formalizes part of that reduction. Its middle-range theorem has explicit hypotheses. The calculations on 21 through 299 remain external to Lean.

See the [verification record](docs/status.md) for what has been checked and what remains. The [verification guide](REPLAY.md) distinguishes startup tests, archived reference data, fresh calculations and kernel checks.

## Start here

From a clean checkout, use 64-bit CPython 3.11 or later on Linux. The startup check needs only the files in Git and the Python standard library.

```sh
python3 -ISB verify.py smoke
```

This verifies source hashes, checks the adapted [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjectures/ErdosProblems/272.lean), loads the pivot inputs and works out a [61-point example](docs/example.md). It also checks the upper-range schedule, shared inputs and diagnostic placements. These tests do not run the full proof.

Six archives accompany [version 3.7.2](https://github.com/samyakj5/erdos-272/releases/tag/v3.7.2). The two `erdos-272-n21-*.tar` files hold certificates. The four `erdos-272-lean-*.tar.gz` files hold generated Lean source files and large proofs. Download all six assets from the matching release to a directory outside the checkout. For example, with the archives in `../assets`, run

```sh
python3 -ISB verify.py list
python3 -ISB verify.py unpack ../assets
python3 -ISB verify.py check
```

The command checks archive and member hashes against [FILES.json](FILES.json). To unpack one family, append `--only n21` or `--only lean`. Use the same option for `check`. The GitHub source ZIP alone omits the six archives. Allow at least 7 GB for the source and archive files together, plus separate workspace for builds, dependencies and logs. Follow the [verification guide](REPLAY.md) in a fresh working copy.

## Paper

The [typesetting instructions](paper/README.md) build the 525-page PDF without the verification archives. Section numbers and page references in this release refer to v3.7.2. GPT-6.3 Astra agents developed most of the argument, prepared code and performed internal audits. See the acknowledgments on page 525 for the role of AI in the manuscript and formalization.

To report an error, please cite the page, statement, input or failing command, along with the version and any relevant output. [Open an issue](https://github.com/samyakj5/erdos-272/issues).

The adaptation retains the [upstream license](buildkits/Lean/endpoint-review-v2/LICENSE-formal-conjectures.txt) and archived [question text](buildkits/Lean/endpoint-review-v2/source-272.lean.txt).
