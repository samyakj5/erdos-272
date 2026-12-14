# Recompute the 710 upper pivots

Use 64-bit Linux, Python 3.11 or later with ctypes and assertions enabled, GNU g++ with C++17 and UBSan, and a POSIX shell. The stack hard limit must be at least 64 MiB or unlimited.

From the release root, run the following commands. Choose a new output directory on a writable filesystem that allows executables.

```sh
python3 -ISBu buildkits/pivot710.py --list
python3 -ISBu buildkits/pivot710.py --out ../fresh710
```

The first command checks the selected source hashes and lists the inputs. The supplied inventories also name historical files omitted from this release. The second command regenerates the rank masks and fee checks, then verifies the supplemental and ordinary comparisons. This sequential run can take many hours.

Require both commands to exit successfully and the calculation to end with

```text
Ordinary trials 467381 base certificates 176 zero trials 175
CHECKED union 710 nominal inputs, 705 ordinary plus 6 supplements minus 1 overlap
```

The board 46 pivot at position 19 appears in both sets and counts once. This check covers only the upper pivots for avoidance size six.
