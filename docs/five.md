# Portico, Penthouse, weighted triples and size five

Use a fresh writable copy on 64-bit Linux with CPython 3.11 or later, a POSIX shell and a C++17 compiler named `c++` on PATH. The compiler needs GNU-style bit builtins, shared object support and the undefined-behaviour sanitizer runtime. The filesystem must permit colon filenames and execution of locally built binaries. No Python packages or network access are needed.

Run once from the release root before the separate size-six endpoint checks. Allow several hours for the serial calculation.

```sh
python3 -IBu buildkits/clean_five.py
```

The driver verifies the packaged inputs, rebuilds the primitive lists and compares the 54 Portico, 16 supplementary and 42 Penthouse rows. It checks all 2,318 weighted cases including the independent refinement at (30,13,13). It regenerates 1,106 size-five tasks and 935 article tasks, using D for the single inconclusive B input (51,8,25). The size-five archive logs listed in the original manifest are intentionally omitted. The driver filters those entries and checks the fresh outputs.

Require exit status zero and the final line

```text
PASS Portico, Penthouse, weighted triples and size-five ledger
```

Keep `buildkits/porticoKit/replay/` for the subsequent endpoint checks at 37, 48 and 59. Those checks remain separate. If the command fails or stops early, retry in a fresh copy.
