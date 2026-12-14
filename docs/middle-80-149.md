# Low80 reproduction

This check covers boards 80–149, both values of k in {5, 6}, every height from k through 10, and all three witness alternatives.

Use 64-bit Linux with 32-bit C integers, CPython 3.11 or later with assertions enabled, GCC, G++ with C++17, unsigned 128-bit arithmetic, the UBSan runtime and GNU coreutils. The working filesystem must allow writes and shared-library loading.

Run from the release root. The fresh calculation writes to a new directory outside the source kit.

```sh
set -eu
umask 077
kit="$PWD/buildkits/low80Kit"
(
  cd buildkits
  printf '%s  %s\n' 6ce9ef565711fddfadd1a2b5a5ddbd8bb7eeb3166dcf9abdf985d9db1a53d16a low80Kit.sha256 | sha256sum -c -
  sha256sum --quiet -c low80Kit.sha256
)
run=$(mktemp -d "$PWD/low80-run.XXXXXXXX")
(cd "$run" && python3 -IBu "$kit/replay.py")
(cd buildkits && sha256sum --quiet -c low80Kit.sha256)
```

Require all commands to exit zero and the replay to end with this exact line.

```text
PASS replay 70 boards, 770 triples, 2310 alternatives, 669882 boxes, 0 unresolved
```

The earlier `PASS records` covers only the saved comparisons. The replay builds four libraries and recomputes all 33 alternatives per board. See `buildkits/low80Kit/GUIDE.md` for the band totals and instructions for inspecting the new logs.
