#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
python3 -IB correspondence.py
lake build Conjectures
lake env bash verify_bridge.sh
