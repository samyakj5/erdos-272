set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work/shape" "$work/check" "$work/list";rmdir "$work"' EXIT
for c in shape_check independent;do
  if [ "$c" = shape_check ];then t=shape;else t=check;fi
  c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$c.cpp" -o "$work/$t"
done
"$work/shape" >"$work/list"
"$work/check" <"$work/list"
