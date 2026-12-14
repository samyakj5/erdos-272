set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export GO111MODULE=off GOWORK=off GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off
export GOMAXPROCS="${GOMAXPROCS:-4}"
go run verify.go "$GOMAXPROCS" <jobs21.txt >"$tmp/replay.log"
go run empty.go >"$tmp/empty.log"
(cd branch166 && go run verify.go b10.gz a0.gz b17.gz) >"$tmp/centers.log"
python3 -IB crosscheck.py "$tmp"
