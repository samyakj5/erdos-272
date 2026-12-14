# Geometric checks on boards 150–299

Use 64-bit Linux with CPython 3.11 or later, a C++17 compiler named `c++`, and its undefined-behavior sanitizer and runtime installed locally. Keep both source kits unchanged. Start at the release root with unused paths `buildkits/native150` and `groups150`.

```sh
set -eu
python3 -IBu buildkits/upper_groups.py plan
export LD_LIBRARY_PATH="$PWD/buildkits/native150/independent/assembled150/algebra${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
python3 -IBu buildkits/phase150QA/prepare.py buildkits/upper150 buildkits/native150
python3 -IBu buildkits/upper_groups.py run --out groups150
python3 -IBu buildkits/upper_groups.py check --out groups150
```

The export lets the Linux dynamic loader find the new local libraries during both preparation and replay. Keep it in effect for all parts, setting the absolute path from the root of the same checkout. Require zero exits, the preparation message `Local native comparisons passed`, and the final line

```text
PASS upper geometry 256 groups, 8994 primary codes, 13260783 boxes
```

The driver selects groups containing a second minimum of at least seven. Ten groups covered entirely by direct checks drop out. The older guide's `prior-native` option selects a different subset. Only L0903, L2890 and L2895 use the native driver to reproduce the strict counts at equal minima ten on boards 150–158. Keep the other groups in Python. From 258 onward one code covers both terminal witness alternatives.

The default run is serial. For P assigned slots, replace the run command with one invocation per index I from zero through P−1, adding `--parts P --part I`. Use the same build and output directory. Check once after every slot succeeds.

For the full archive, append `--archive` to plan, run and check. A completed primary run can share its build and results with this extension. Expect `PASS upper geometry 266 groups, 8994 primary codes, 13266656 boxes`. These checks cover the geometric computations only. The direct and large-first-minimum arguments have separate checks.
