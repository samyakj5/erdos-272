# Size-six common-pair endpoints at 37, 48 and 59

Complete the shared Portico and size-five calculation once in a fresh writable release copy. From the release root run `python3 -IBu buildkits/clean_five.py` as described in the size-five guide. Require exit zero and the final line `PASS Portico, Penthouse, weighted triples and size-five ledger`. This regenerates the primitive supports, compares the 54, 16 and 42 sweep records and verifies the reserve table. If this run already succeeded, reuse the same copy and its `buildkits/porticoKit/replay/` directory.

Run the following in Bash from the release root with Python 3.11 or newer and `cmp` available. The table generator writes into its working directory.

```bash
set -euo pipefail
(
  cd buildkits/porticoKit
  for f in direct compare locate reserve
  do
    cmp "replay/$f.log" "portico/$f.log"
  done
  d=mid56/agents/algebra/check42
  python3 -IBu "$d/endpoints.py" > replay/endpoints.log
  cmp replay/endpoints.log portico/endpoints.log
  (cd replay && python3 -IBu "../$d/endpoint_orig.py" 37 48 59 > endpoint_orig.log)
  cmp replay/endpoint_orig.log portico/endpoint_orig.log
  for n in 37 48 59
  do
    cmp "replay/pairs$n.tsv" "$d/pairs$n.tsv"
  done
  python3 -IBu "$d/endpoint_crosscheck.py" > replay/endpoint_crosscheck.log
  cmp replay/endpoint_crosscheck.log portico/endpoint_crosscheck.log
  echo "PASS size-six endpoints 37 48 59"
)
```

Require zero exit and the final PASS line. The three comparisons replace the initial nonpositive reserve margins at these endpoints.

| Board | Threshold | Placements | Joint residue tests | Minimum margin in quarters | Forward checks |
|---:|---:|---:|---:|---:|---:|
| 37 | 7 | 703 | 56 | 1 | 39 |
| 48 | 8 | 1,152 | 136 | 2 | 6 |
| 59 | 9 | 1,770 | 44 | 38 | 1 |

The regenerated tables retain the margins before the special progression correction. At board 48, zero-based point 10 and pivot 25, the correction adds 75 quarters to −61, giving 14. The overall minimum of 2 occurs elsewhere.
