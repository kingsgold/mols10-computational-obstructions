#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

export PYTHONDONTWRITEBYTECODE=1

PYTHON="${PYTHON:-python3}"
CC="${CC:-cc}"
CXX="${CXX:-c++}"

MODE="core"
if [[ $# -gt 0 ]]; then
    case "$1" in
        --full-drat)
            MODE="full-drat"
            shift
            ;;
        --core)
            MODE="core"
            shift
            ;;
        -h|--help)
            echo "Usage: ./reproduce_all.sh [--full-drat]"
            exit 0
            ;;
        *)
            echo "Unknown option: $1 (expected --full-drat)" >&2
            exit 2
            ;;
    esac
fi

if [[ $# -gt 0 ]]; then
    echo "Unexpected extra arguments: $*" >&2
    exit 2
fi

mkdir -p build

echo "[1/2] Compiling C/C++ verification and solver tools (-O2)..."
"$CC" -O2 -Wall -Wextra verifier/drat_check.c -o verifier/drat_check
"$CXX" -O2 -std=c++17 -Wall -Wextra src/exact_mate_bnb.cpp -o build/exact_mate_bnb
"$CXX" -O2 -std=c++17 -Wall -Wextra src/fast_drat_trim.cpp -o build/fast_drat_trim

echo "[2/2] Running verification suite (--mode $MODE)..."
exec "$PYTHON" -B src/reproduce_verify.py --mode "$MODE"
