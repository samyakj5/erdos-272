#!/bin/bash
# From agents/algebra, rebuild the C++ modules for the geometric replays.
set -eu
compile() {
    folder="$(dirname "$1")"
    name="$(basename "$1")"
    test -f "$1.cpp"
    if [ "$(uname -s)" = Darwin ]; then
        clang++ -I. -O3 -std=c++17 -ffreestanding -nostdinc -fno-exceptions -fno-stack-protector -fno-math-errno -emit-llvm -c "$1.cpp" -o "$1.bc"
    else
        c++ -I. -O3 -std=c++17 -fPIC -shared -fno-exceptions -fsanitize=undefined -fno-sanitize-recover=undefined -fno-math-errno "$1.cpp" -o "$folder/lib$name.so"
    fi
}
for d in check42 check60 check70 check80 check120; do
    for m in sharp corr reactor atlas flank; do
        if [ -f "$d/$m.cpp" ]; then compile "$d/$m"; fi
    done
done
for m in sharp corr flank tidemap7 tidecluster6 harvest7 vessel6 wideopen6 ferry7 bowline7 spool6 portside6 portside7; do
    compile "$m"
done
