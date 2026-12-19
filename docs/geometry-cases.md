# Finding a Section 6 case in the public results

Suppose a family on $22\le n\le299$ exceeds the proposed maximum. After the [preliminary reduction](coverage.md), let $h$ and $k$ be the largest and second largest minimum avoider sizes. This page concerns $7\le k\le h\le 1+\lfloor n/2\rfloor$. Choose the witness alternative $j=1,2,3$ as in [the coverage note](coverage.md#choosing-the-alternative).

The [case reader](../examples/geometry_cases.py) answers two questions. Which comparison does the paper direct a triple $(n,k,h)$ to? For triples assigned to geometry, does the [public output](ci-numerical/geometry.zip) contain the requested alternative? The commands need only a checkout and Python 3.11 or later.

~~~bash
python3 -ISB examples/geometry_cases.py
python3 -ISB examples/geometry_cases.py --case 66 8 8 1
python3 -ISB examples/check_numerical_ci.py geometry --show geometry-report/core-10.txt
python3 -ISB examples/check_numerical_ci.py geometry --show geometry-report/mixed.txt
~~~

For $(66,8,8,1)$ the second line of `core-10.txt` records call 83. Its list contains 81, the code $10h+j=81$. The first line of `mixed.txt` records the additional common-five calculation for that same call. The reader checks the call number on each of the 41 boards requiring this extra calculation, which together use 20,599 boxes.

## What each route covers

The table assigns one route per triple, taking the height bound first when estimates overlap. With $m=\lfloor n/2\rfloor$, each board has $\binom{m-4}{2}$ choices of $k,h$. The number of triples is therefore $2(\binom{146}{3}-\binom{7}{3})=1{,}016{,}090$.

| Route in the order used | Triples | Geometry codes |
| --- | ---: | ---: |
| [Height proposition](../paper/tex/large.tex#L1568) | 1,011,012 | |
| [Two common points below thresholds 7, 8 and 9](../paper/tex/large.tex#L2339) | 200 + 144 + 75 | |
| [One anchor for 42–59](../paper/tex/large.tex#L2492) | 45 | |
| [Grouped tests at 7 and 8](../paper/tex/large.tex#L2707) | 639 | 1,917 |
| [Grouped tests at 9 and 10](../paper/tex/large.tex#L2736) | 177 | 531 |
| [Separate tests at 11 and 12](../paper/tex/large.tex#L2882) | 94 + 48 | |
| [Geometry on 150–257](../paper/tex/large.tex#L2785) | 1,766 | 5,298 |
| [Fixed pair at threshold 15](../paper/tex/large.tex#L2830) | 42 | |
| [Geometry on 258–299](../paper/tex/large.tex#L2833) | 1,848 | 3,696 |
| Total | 1,016,090 | 11,442 |

The first row uses the five ranges of the height proposition. For $k\ge7$ these reduce to cutoffs $11,12,13,16$ at $n=22,150,210,258$, respectively. The fixed-pair estimates use the fact that every member smaller than $k$ contains both marked points. At $k=7$, a seven-element member contains the first point when $h\ge8$. The [one-anchor bounds](../paper/tex/large.tex#L2502) use this on 42–50 and the corresponding fact for members of sizes seven and eight when $h\ge9$ on 42–59.

## How to read a grouped test

Through 149, expand each list of integer codes printed by a successful call. On 150–257, expand the board and height intervals printed in each output and match them to the [selected ranges](../buildkits/upper150/independent/assembled150/review/band150/selected.log). A second branch with `pair=True` denotes alternative 3. The walk and corridor outputs have no printed interval, so the reader checks their selected row has $k=h=10$, $j=1$ and the same board and box count.

From 258 onward the [paper groups alternatives 2 and 3](../paper/tex/large.tex#L2833). For instance, the two commands below point to line 3 of `upper/bridge265.log`, a joint test at $k=13$ with $13\le h\le15$.

~~~bash
python3 -ISB examples/geometry_cases.py --case 265 13 14 3
python3 -ISB examples/check_numerical_ci.py geometry --show geometry-report/upper/bridge265.log
~~~

The reader rejects a missing, extra or repeated geometry code, even if the totals agree. It checks the numerical indices against the stated routes. A row with an empty last column points to a separate estimate. The reader does not prove those estimates, the validity of grouping alternatives together or the bounds used inside the computations. See the [Lean inputs](inputs-ci.md) and [public run records](numerical-ci.md) for the scope of the other checks.
