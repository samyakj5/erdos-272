#!/bin/bash
# Run from agents/algebra in a clean copy. Run corebuild.sh first.
set -eu
for d in ../../independent/next279/algebra ../../independent/next279/vault/algebra; do
    for f in reactor atlas flank contour sharp corr fast_side; do
        test -s "$d/$f.cpp"
        if [ "$(uname -s)" = Darwin ]; then
            clang++ -I"$d" -O3 -std=c++17 -ffreestanding -nostdinc -fno-exceptions -fno-stack-protector -fno-math-errno -emit-llvm -c "$d/$f.cpp" -o "$d/$f.bc"
        else
            # The final three units are accessed as stand-alone modules only on Darwin.
            case "$f" in sharp|corr|fast_side) continue;;esac
            c++ -I"$d" -O3 -std=c++17 -fPIC -shared -fsanitize=undefined -fno-sanitize-recover=all "$d/$f.cpp" -o "$d/lib$f.so"
        fi
    done
done
