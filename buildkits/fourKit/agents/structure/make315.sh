#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$(uname -s)" = Darwin ];then
    /opt/homebrew/opt/llvm/bin/clang++ -O3 -std=c++17 -ffreestanding -nostdinc -fno-exceptions -fno-stack-protector -fno-math-errno -emit-llvm -c wing315.cpp -o wing315.bc
else
    c++ -O3 -std=c++17 -fPIC -shared -fno-exceptions -fno-stack-protector -fno-math-errno wing315.cpp -o libwing315.so
fi
