#!/bin/bash
set -eu
cd "$(dirname "$0")"
dest=$(mktemp -d "$PWD/bridge.XXXXXXXX")
export LEAN_PATH="$dest:$LEAN_PATH"
for module in FormalConjecturesForMathlib.Combinatorics.AP.Basic Definitions Bridge Tail Strong OuterBridge
do
    path=$(printf '%s' "$module" | tr . /)
    mkdir -p "$dest/$(dirname "$path")"
    lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$dest/$path.olean" "$path.lean"
done
lean -j1 -DautoImplicit=false -DwarningAsError=true Audit.lean
leanchecker --fresh --verbose OuterBridge
printf '%s\n' 'Fresh replay passed for OuterBridge and its imports.' \
    'The all-board equality still requires the interval from 21 through 299.'
