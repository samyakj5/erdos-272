set -euo pipefail
cd "$(dirname "$0")"
python3 -IBu forms.py > forms.log
for s in iris arched;do
 c++ -O3 -std=c++17 -fPIC -shared -fsanitize=undefined -fno-sanitize-recover=all "$s.cpp" -o "lib$s.so"
done
python3 -IBu arched7.py
