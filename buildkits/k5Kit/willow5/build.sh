set -eu
cd "$(dirname "$0")"
for name in birch arnica fir basil outer426 junfast;do
  ${CXX:-c++} -fPIC -shared -O3 -std=c++17 -Wall -Wno-unused -Wno-misleading-indentation ${CHECKFLAGS:-} -o "lib$name.so" "$name.cpp"
done
