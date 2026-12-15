#!/usr/bin/env bash
# Run only in a new, disposable GitHub Linux checkout. The release uses four
# source archives for Lean. The two archives for n = 21 are unrelated.
set -euo pipefail
group=$1
test "$GITHUB_REPOSITORY" = samyakj5/erdos-272
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
test "$GITHUB_EVENT_NAME" = workflow_dispatch
test "$RUNNER_OS" = Linux
ulimit -s 65536
echo "Group $group on $GITHUB_SHA in run $GITHUB_RUN_ID"
kit=buildkits/Lean/endpoint-review-v2
test ! -e "$kit/.lake"
test ! -e "$RUNNER_TEMP/out"
test ! -e "$RUNNER_TEMP/tools"
# Download only the source assets and validate their SHA-256 before extraction.
python3 -ISBu - <<'PY'
from pathlib import Path
import os
import runpy
import subprocess as sp
import tempfile

v = runpy.run_path('verify.py')
files, assets = v['inventory']()
base = 'https://github.com/samyakj5/erdos-272/releases/download/v3.7.2/'
names = sorted(n for n in assets if n.startswith('erdos-272-lean-'))
v['require'](len(names) == 4, 'Incorrect archive count')
with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as d:
    for n in names:
        dest = Path(d) / n
        sp.run(['curl', '-fLsS', '--retry', '5', '--retry-all-errors', '--proto', '=https',
                '--proto-redir', '=https', '-o', dest, base + n], check=True)
        v['verify_file'](dest, *assets[n])
        print(n, assets[n][0])
        v['unpack'](files, dest, n)
        dest.unlink()
PY
cd "$kit"
imports="$RUNNER_TEMP/mathlib.txt"
out="$RUNNER_TEMP/out"
script=../../../examples/endpoint_ci.py
python3 -ISBu "$script" "$group" --out "$out" --imports "$imports"
bash ../../../examples/install_lean_ci.sh "$RUNNER_TEMP/tools" "$imports"
export PATH="$RUNNER_TEMP/tools/bin:$PATH"
threads=3
case $group in
  upper*) threads=4 ;;
  join) threads=2 ;;
esac
python3 -ISBu "$script" "$group" --out "$out" --inputs "$RUNNER_TEMP/incoming" --jobs "$threads"
df -h .
