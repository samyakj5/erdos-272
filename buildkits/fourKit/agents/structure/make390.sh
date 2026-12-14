#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$(uname -s)" = Darwin ];then
    /opt/homebrew/opt/llvm/bin/clang++ -O3 -std=c++17 -ffreestanding -nostdinc -fno-exceptions -fno-stack-protector -fno-math-errno -emit-llvm -c wing390.cpp -o wing390.bc
else
    c++ -O3 -std=c++17 -fPIC -shared -fno-exceptions -fno-stack-protector -fno-math-errno wing390.cpp -o libwing390.so
fi
