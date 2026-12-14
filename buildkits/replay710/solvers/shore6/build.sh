set -eu
cd "$(dirname "$0")"
${CXX:-c++} -O3 ${CHECKFLAGS:-} -std=c++17 -fPIC -shared -fno-exceptions -fno-stack-protector -fno-math-errno soft425.cpp -o libsoft425.so
