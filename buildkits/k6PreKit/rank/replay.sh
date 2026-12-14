set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
work=$(mktemp -d)
trap 'rm -f "$work/shape" "$work/grid.so" "$work/shapes.txt";rmdir "$work"' EXIT
flags=(-O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all)
c++ "${flags[@]}" shape_check.cpp -o "$work/shape"
"$work/shape" >"$work/shapes.txt"
c++ "${flags[@]}" -fPIC -shared grid.cpp -o "$work/grid.so"
python3 -IBu grid.py "$work" "$@"
python3 -IBu -c "import sys;sys.path.insert(0,'.');import tricap6_short as m; assert m.test(4)==73 and m.test(5)==41;print('PASS short tariffs')"


