set -eu
cd "$(dirname "$0")"
for file in ap407 ap411 soft425 soft430 trace422 outer426
do
  c++ -std=c++17 -fPIC -shared -O3 -fsanitize=undefined -fno-sanitize-recover=all "$file.cpp" -o "lib$file.so"
done
