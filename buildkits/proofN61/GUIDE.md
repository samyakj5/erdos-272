# Short members through a pair

These are the finite checks for the support bound at thresholds five and six. Both scripts run offline with Python 3.11 or later using the standard library and assertions enabled.

## Check the displayed arithmetic

    python3 -IB support_counts.py

The columns indexed by support size 0 through 3 should give `1 3 8 0` for threshold five, and `1 3 8 18` for threshold six. The script generates the normalized extra positions by placing two anchors in a string. It checks the closure rule, both exceptional lists, their incompatibilities and the displayed assignments of distinct representatives.

## Recompute the support bounds

    python3 -IB check_support.py

The program regenerates every support from the allowed ratios and checks all incompatible pairs. It branches on deleting one of two incompatible supports, then finds a matching to distinct positions. Deleting a row can decrease the size of a maximum matching by at most one, so the greatest deficiency occurs on a maximal compatible family. With two anchor positions reserved, the resulting upper bounds minus the board size are as follows.

| Threshold | Closed supports | Incompatible pairs | Minimum member sizes from 2 through one below the threshold |
| --- | ---: | ---: | --- |
| 5 | 12 | 0 | 2, 1, −2 |
| 6 | 30 | 20 | 7, 6, 3, −2 |

The final line should read `PASS`. The first and last entries give the two bounds used for each threshold. This check concerns the short members alone. The separate board comparison package checks the geometric subdivisions.
