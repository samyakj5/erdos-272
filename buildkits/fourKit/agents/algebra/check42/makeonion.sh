#!/bin/bash
set -eu
if [ "$(uname -s)" = Darwin ];then
    /opt/homebrew/opt/llvm/bin/clang++ -I. -O3 -std=c++17 -ffreestanding -nostdinc -fno-exceptions -fno-stack-protector -fno-math-errno -emit-llvm -c onion.cpp -o onion.bc
else
    c++ -I. -O3 -std=c++17 -fPIC -shared -fno-exceptions -fno-stack-protector -fno-math-errno onion.cpp -o libonion.so
fi
