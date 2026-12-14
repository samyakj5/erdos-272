# Checking the Lean proofs

The endpoint library joins the results for 1–19, 20 and ≥300. Its bridge identifies the indexed greatest-element statement with the maximum in the adapted Formal Conjectures definitions. The equivalences leave equality at every board size from 21 through 299 as a Lean proof obligation. The optional supplement supplies partial lemmas for this interval.

Use Linux with GNU coreutils, Bash, Python 3.11 or later and Lean 4.36.0 with Lake. Provision the dependencies pinned in `lake-manifest.json`, including Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Allow substantial time and disk space for the finite proofs and fresh kernel checks.

## Endpoint library

Start at the root of a fresh, writable copy of the extracted archive. Keep the original archive unchanged. Save the output and exit status of each check.

```sh
set -eu
cd buildkits/Lean/endpoint-review-v2
sha256sum --strict --quiet -c SHA256SUMS
sh verify.sh
```

The script checks the archived definitions and proposed answer, builds `Conjectures`, compiles the bridge, checks theorem statements and axiom dependencies, then invokes `leanchecker --fresh --verbose OuterBridge`. Require exit status zero and both final lines

```text
Fresh replay passed for OuterBridge and its imports.
The all-board equality still requires the interval from 21 through 299.
```

## Optional supplement

Continue in `buildkits/Lean/endpoint-review-v2` after the endpoint check succeeds. The following commands copy the sources from `buildkits/Lean/supplement` and the audit from `buildkits/Lean/AuditSupplement.lean`. They append a library target to the working copy's lakefile. For another endpoint check, start from a fresh extraction.

```sh
set -eu
(cd ../supplement && sha256sum --strict --quiet -c SHA256SUMS)
test ! -e Lean272
test ! -e Lean272.lean
test ! -e AuditSupplement.lean
cp -R ../supplement/Lean272 .
cp ../supplement/Lean272.lean ../AuditSupplement.lean .
for module in TriplePrice TripleSupply
do
  p="Conjectures/Erdos272/$module.lean"
  test ! -e "$p"
  cp "../supplement/$p" "$p"
done
sha256sum --strict --quiet -c ../supplement/SHA256SUMS
printf '\n[[lean_lib]]\nname = "Lean272"\n' >> lakefile.toml
export LEAN_NUM_THREADS=1
lake build Lean272
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true AuditSupplement.lean
lake env leanchecker --fresh --verbose Lean272
```

The audit checks declarations in 49 `Lean272` modules plus `TriplePrice` and `TripleSupply`. It permits only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies. Require the audit summary to report 51 modules and every command to exit zero, including the final fresh replay of `Lean272` and its imports.

## Additional middle-range results

The [LeanNext library](../extensions/README.md) is a separate extension to this supplement. Its replay instructions start in the same working directory after the supplement succeeds.
