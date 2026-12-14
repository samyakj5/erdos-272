set -eu
if [ "$(uname -s)" = Darwin ]; then
 /opt/homebrew/opt/llvm/bin/clang++ -O3 -fno-exceptions -fno-rtti -fno-stack-protector -fno-builtin -ffreestanding -emit-llvm -c stairs.cpp -o stairs.bc
else
 g++ -O3 -shared -fPIC -std=c++17 stairs.cpp -o libstairs.so
fi

