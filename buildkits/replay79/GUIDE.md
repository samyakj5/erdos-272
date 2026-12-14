# The 660 comparisons on boards 60 through 79

This package covers 20 board sizes, k equal to 5 or 6, h from k through 10, and the three alternatives j. The objects checked are the numerical comparisons in the manuscript. Their application requires the mathematical reductions and bounds there. This package treats no other board sizes.

## Recorded evidence and arithmetic

Run in the directory containing this guide, with Python 3.11 or later and assertions enabled.

    sha256sum -c SHA256SUMS
    python3 -IB replay.py check

The first command checks the distribution against its inventory. The second checks the source catalogs, selections, dispositions and arithmetic without compiling or searching. It enumerates grid intervals covering a central point and, in the first alternative, those covering a fixed pair at each possible distance. It recomputes every comparison constant, including the optional subtraction for odd boards. It compares all 440 second and third alternatives with the separate assignment in `j23plan.txt` and checks the 88 recorded trace comparisons for `sand` at (62,6,7,1) with reserve 69.

The 684 lines in `records.txt` correspond in order to `plan.tsv`. They retain the selected mathematical output, dropping execution times and unrelated lines. The fields `lo` and `hi` give inclusive bounds on the exterior size o. A dash means there is no subdivision by o in the assignment. The `target` is the integer added to the deficit before division by four, except in the row marked `direct-margin`.

| Calculation | Comparisons | Output lines | Boxes |
| --- | ---: | ---: | ---: |
| First alternative, whole exterior range | 216 | 216 | 7,111,919 |
| First alternative at (61,6,6) | 1 | 11 | 976,799 |
| First alternative at (61,6,7) | 1 | 8 | 566,397 |
| First alternative at (61,6,8) | 1 | 8 | 447,777 |
| First alternative at (61,6,10) | 1 | 1 | 0 |
| Second and third alternatives | 440 | 440 | 1,968,893 |
| Total | 660 | 684 | 11,071,785 |

Each subdivision covers o from 0 through 61 exactly once, including the empty union. For h equal to 7 or 8 the target is 1296 through o equal to 8, then 1295. For h equal to 6 it is 1296 throughout. The separate computation at h equal to 10 gives 24509 − 4·36·96 = 10685.

The selected result at (61,5,5,1) is a separate run of `cover` with the strict driver. It explicitly reports `checked4 = 1143` and 117691 boxes. The short allowance is 69 and the long nonordinary allowance is 530, giving 4(1846 − 69 − 530) − 62² = 1144 before the optional subtraction. The original line omitted this constant. It survives in `strict/history.txt` with its elapsed time removed and is excluded from the count. Its disposition counts agree with the strict run.

The strict folder includes the exact successful output as `stdout.txt`, the command, and the original relative digest lists. The reader checks the pinned receipt digest, the recorded empty error-stream digest, the command, output and two inventories. It compares the 127 selected files of the strict profile with the 160-entry source inventory, allowing the documented Darwin-only change to `speed70.py`. The remaining source entries belong to other entry points or build paths. The five compiled kernels and the timing and toolchain files are omitted. Kernel digests identify the original binaries only. Rebuild the kernels from the supplied sources for verification.

Some selected successful lines also come from batches containing incomplete attempts on other choices. The recorded check alone cannot attest the code used in a past run or establish that any box was correctly discarded.

## Full offline replay

Use a 64-bit Linux system with Python 3.11 or later, a POSIX shell, `cc`, and a GNU-compatible `c++` compiler with C++17, 128-bit integers, builtins and the undefined-behavior sanitizer installed locally. Leave assertions enabled. Choose a new writable output directory. The following commands run the entire calculation serially and then separately reread its new numerical output.

    ulimit -s 65536
    python3 -IBu replay.py run fresh
    python3 -IB replay.py audit fresh

Allow substantial computation time for over eleven million boxes. There is no external service or package installation. A full run checks the source inventory and recorded arithmetic first. It then prepares separate source trees from the profiles in `catalog.tsv`. Each path under `sources` has a storage group as its second component. Strip those first two components to get its path within each listed profile. Byte-identical files can occur in several profiles. Two unused Darwin library defaults are reduced to the library name. Only Linux operation of the specified entry points is supported.

The program builds the C phase routine and the C++ grid libraries from source, reusing builds with identical inputs. It checks the primitive allowances at sizes 5, 6 and 7 with `proofprices.py`, the signed pattern lists and fees 75, 140 and 66 with `audit.py` and `certify.py`, and the 33 and 36 scalar entries with `scalar61.py`. The latter uses the final FULL lines generated by `scalar61.cpp`. The scalar and primitive tables are compared with the actual Python sources used for the comparisons.

Next it launches a fresh Python interpreter for every line of the plan. A whole comparison uses `check42/low80.py` with its method, board size and the code 1000k + 10h + j. The box limit for `cover` is 250000, as in the strict run. For other whole comparisons the limit is 1600000. The four h equal to 6 partition methods have individual scripts ending in `part.py`. The h equal to 7 and 8 partitions use `north/check.py`. The separate margin is regenerated by `ten.py`. The strict replay uses the supplied `low80.py` without editing it.

The program requires a zero exit code and validates the key, method, range, explicit comparison constant, recorded box count and total dispositions before accepting a new log. It requires the exact board-61 result from `ten.py`. A stopped or failed job can leave a file ending in `.pending`. The `audit` command reads the accepted comparison logs in `fresh/logs`. It does not rerun the auxiliary programs or attest process exits independently. Only a completed full run includes those checks. A change of box count fails the exact reproduction check even if a different traversal might also prove the inequality.

## Focused runs

For a subset append one or more labels. A label contains the board and code separated by a colon, with the inclusive endpoints appended for a partition. These examples use a separate output tree.

    python3 -IBu replay.py run sample 61:5051 61:6061:5:5 61:6071:0:8 61:6081:9:11 61:6101
    python3 -IB replay.py audit sample 61:5051 61:6061:5:5 61:6071:0:8 61:6081:9:11 61:6101

A subset skips the auxiliary regenerations. To inspect the manuscript's separate schedule for the second and third alternatives after preparing a full run, use

    python3 -IB fresh/local/agents/algebra/check42/j23.py --check
    python3 -IB fresh/local/agents/algebra/check42/j23.py --list

The optional command below repeats those 440 comparisons in grouped order with the common local driver.

    python3 -IBu fresh/local/agents/algebra/check42/j23.py --strict

For an additional independent scalar cost check, after preparing a full run, use

    cd fresh/support
    c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all audit_scalar61.cpp -o audit_scalar61
    ./audit_scalar61 7
    ./audit_scalar61 8
