# Erdős problem 272 in Lean

This source package is intended for independent checking of two ranges and their relation to the [Formal Conjectures question](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjectures/ErdosProblems/272.lean#L36-L55). The verification procedure below must finish before a completed replay can be reported.

For a positive integer n, let t(n) be the maximum size of a family of distinct subsets of {1,…,n} whose intersections of distinct members are nonempty arithmetic progressions. A singleton is a progression. There is no further condition on an individual member. Write B(n) = binom(n,2) + ceil(n/4).

The endpoint statement is t(n) = B(n) for 1 ≤ n ≤ 20 or n ≥ 300. The formal reduction still requires the equality for **every n from 21 through 299 inclusive**. The package makes no claim of full coverage on this interval. No external finite certificate is invoked.

## Declarations

* The indexed theorem `Conjectures.Erdos272.erdos_272_outer_20_300` in [Outer.lean](Conjectures/Erdos272/Outer.lean) joins `erdos_272_to_19`, `erdos_272_twenty` and `erdos_272_300`. It gives the greatest realizable cardinality, including attainment. The similarly named `erdos_272_outer` in FifteenHundred.lean has a different range.
* [Definitions.lean](Definitions.lean) preserves the two problem definitions and supplies `fun n => n.choose 2 + (n+3)/4` for the open answer field. The division is natural-number division. [Bridge.lean](Bridge.lean) identifies the resulting maximum with the indexed greatest-element formulation. The finite cardinality condition in [the progression definition](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean#L44-L45) excludes infinite length on finite intersections. A zero step with positive length produces a singleton, representable with step one.
* [OuterBridge.lean](OuterBridge.lean) supplies `Erdos272.outer_value_20_300` in the adapted definitions. The exact all-positive-integers question occurs on the left of two equivalences. The right side of `Erdos272.remaining_21_299` asks for indexed greatest-element statements on the remaining boards. The right side of `Erdos272.remaining_values_21_299` asks directly for their maximum values. Neither equivalence discharges that requirement.
* [Strong.lean](Strong.lean) gives a separate eventual equality and the [linear-error theorem](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/FormalConjectures/ErdosProblems/272.lean#L81-L84). Its proof uses no finite-range premise.

This is an independent adaptation. The reference file source-272.lean.txt contains the archived open placeholders and is used as text only. The upstream revision uses Lean 4.33.1. The adaptation uses Lean 4.36.0 with adjusted imports and omits classification attributes. The AP library and the reference file come from commit dafc97c41c5b3807281840878d096534769e7876 under the [Apache 2.0 license](LICENSE-formal-conjectures.txt). The package makes no statement about upstream acceptance.

## Replay

Use a fresh source directory, Lean 4.36.0, Bash and Python 3.11 or later. The manifest pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Check the package inventory first.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB correspondence.py
```

On a system with GNU coreutils, `sha256sum -c SHA256SUMS` also works. The text check compares the two definitions, the proposed answer, the full question used in the equivalences and the linear-error signature. It reads the two archived reference sources using pinned digests.

Provision the pinned dependency sources and compiled Mathlib cache in the usual Lake environment. If these are already installed locally, proceed directly to the second command. The cache command may need network access.

```sh
lake exe cache get
sh verify.sh
```

Allow substantial time, memory and disk for the finite proof terms and the additional fresh replay. MODULES lists the 9,269 underlying proof modules. The corrected outer theorem and adaptation are additional sources. Lake builds the endpoint library. The bridge script compiles the adaptation into a fresh directory, checks the explicit theorem types in [Audit.lean](Audit.lean) and rejects axiom dependencies outside propext, Classical.choice and Quot.sound. The final step invokes `leanchecker --fresh --verbose OuterBridge` with the entire joined import closure. Retain the full output and exit status. An interrupted replay leaves the fresh check unconfirmed.
