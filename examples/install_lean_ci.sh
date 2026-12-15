#!/usr/bin/env bash
# In a fresh, disposable Linux checkout, inside the endpoint directory.
# Argument one is an absolute new directory. Argument two lists Mathlib imports.
set -euo pipefail
test "$#" -eq 2
tools=$1
list=$2
test "$tools" = "$(realpath -m "$tools")"
test ! -e "$tools"
test ! -e .lake
test -s "$list"
test "$(uname -sm)" = 'Linux x86_64'
echo '2b088fd2574d9906969c5847ad6fb8a867f9d9aacf7c18a8ec37798bf281987f  lake-manifest.json' | sha256sum -c -
echo 'e0969d0d600c47e8ebbfaa20be26ede7a4cff08a373c6af93c7506545566a143  lakefile.toml' | sha256sum -c -
echo '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain' | sha256sum -c -
mkdir "$tools"
archive="$tools/lean.tar.zst"
curl -fLsS --retry 4 --retry-all-errors --proto '=https' --proto-redir '=https' \
  https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst -o "$archive"
echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  $archive" | sha256sum -c -
tar --zstd -xf "$archive" -C "$tools" --strip-components=1
rm "$archive"
export PATH="$tools/bin:$PATH" GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=3
unset LEAN_PATH ELAN_HOME
lean --version
lake --version
python3 -ISBu - <<'PY'
import json
from pathlib import Path
import subprocess as sp
import time

deps = json.loads(Path('lake-manifest.json').read_bytes())['packages']
for item in deps:
    name, url, rev = (item[k] for k in ['name', 'url', 'rev'])
    p = Path('.lake/packages') / name
    p.mkdir(exist_ok=False, parents=True)
    print('Fetching', name, rev)
    git = ['git', '-C', str(p)]
    sp.run(git + ['init', '-q'], check=True)
    sp.run(git + ['remote', 'add', 'origin', url], check=True)
    for i in range(4):
        proc = sp.run(git + ['fetch', '--quiet', '--no-tags', '--depth=1', 'origin', rev])
        if proc.returncode == 0:
            break
        if i == 3:
            proc.check_returncode()
        time.sleep(3 * (i + 1))
    sp.run(git + ['checkout', '-q', '--detach', rev], check=True)
    if sp.check_output(git + ['rev-parse', 'HEAD'], text=True).strip() != rev:
        raise RuntimeError(name)
PY
mapfile -t imports < "$list"
test "${#imports[@]}" -gt 0
printf '%s\n' "${imports[@]}" | LC_ALL=C grep -Ev '^Mathlib\.[A-Za-z0-9_.]+$' > "$tools/bad-imports" || test $? -eq 1
test ! -s "$tools/bad-imports"
lake exe cache get "${imports[@]}"
test ! -e .lake/build/lib/lean/Conjectures
df -h .
