set -eu
cd "$(dirname "$0")"
c++ -O3 -std=c++17 -fPIC -shared -fno-exceptions -fno-stack-protector -fno-math-errno soft425.cpp -o libsoft425.so
