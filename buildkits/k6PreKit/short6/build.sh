set -eu
cd "$(dirname "$0")"
c++ -std=c++17 -O3 -fno-exceptions -ffp-contract=off -fno-math-errno -fsanitize=undefined -fno-sanitize-recover=all -shared -fPIC cedrus.cpp -o libcedrus.so
