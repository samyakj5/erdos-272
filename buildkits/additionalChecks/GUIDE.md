# Additional finite comparisons

This directory supplements the arithmetic checks in the middle-board and upper-board packages. The seven programs use only the included source files and Python 3.11 or later with assertions enabled. Keep this directory unchanged and write receipts to a new sibling directory. The file manifest.tsv gives the checks, arguments, mathematical subjects and locations in the reviewed draft. A dash means no argument.

## Check the distribution

Run the following in this directory.

~~~sh
python3 -IB verify.py --audit
python3 -IB verify.py --self-test
~~~

Both commands check file names, hashes, the local module dependencies and the assignment of prices to the required cases. The second includes negative tests in memory. Neither runs the numerical comparisons. Use the optional --expect argument with a separately supplied SHA-256 digest of SHA256SUMS for an external check on the distribution. File names and contents determine the digest. Modification times and local paths do not enter it.

## Recalculate

~~~sh
python3 -IB verify.py --run ../additional-results
python3 -IB verify.py --results ../additional-results
~~~

The first command executes all seven programs with assertions enabled, requires a successful exit and checks each output. It writes receipts.tsv only after every comparison passes. The second checks the hashes and required entries of these receipts without recalculating. An incomplete or altered receipt directory fails verification. The receipts are local consistency records. They do not authenticate an external machine or replace an independent calculation.

## Mathematical scope

* supplement.py checks the exceptional shape list and gap allowances. small_threshold.py supplies the fixed-pair and one-anchor tests excluded from rows 26 and 30 of the main price schedule. The latter program checks 12,997 fixed-pair iterations, plus 1,526 and 2,753 iterations for the two additional avoidance thresholds.
* check_rates.py compares the exceptional allowances at 21 and 32 with the tables used by redtide. check_price7.py checks the tables at 23 and 24, the radius restriction, and the bounds on single lines and occurrences through a point. price_links.py includes the strengthening to 94 and the bound 121. The optional transcript comparison in that program is outside this run.
* check_mixed.py concerns interior triples and exterior payments. It checks the individual minima and the entire packed table BOOK72, including 115 shapes of maximum primitive span 20 and terminal allowance 744. The two tables at 88 and the table at 96 still require the main price schedule.
* check_extreme.py concerns the combined count at different clipping thresholds. The program checks the full 1,917-choice schedule before selecting the 891 choices with larger first minimum on boards through 119. It sets aside the 423 choices in the check80 willowrun calculation with first minimum above eight. That path retains the original initial-list price. The other 468 choices each receive separate comparisons at thresholds two and three. A ROW record gives n, k, h, alternative, threshold, difference between initial prices, available saving and margin, in that order. All 936 margins must be strictly positive. The minimum must be four, attained at (97,7,8,3,3) with initial difference 46 and saving 50.

The included middleCore subtree consists only of arithmetic inputs needed by these programs. Some files are read solely for their constants or for specific function definitions. They need not be standalone entry points. In particular the comparison at different thresholds extracts the designated functions without importing simulation or solver modules.

These checks supply finite parts of the arguments. The definitions, validity of the estimates under each branch's assumptions, remaining comparisons, complete case coverage and the formal proof packages require separate verification.
