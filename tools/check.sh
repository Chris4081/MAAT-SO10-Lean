#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
. ./tools/env.sh
mkdir -p logs
lean --version >logs/version.txt
lake --version >>logs/version.txt
cat logs/version.txt
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by)([^[:alnum:]_]|$)' MAATSO10.lean MAATSO10/*.lean tools/*.lean; then
  echo 'Unexpected declaration, placeholder or evaluation shortcut.' >&2
  exit 1
fi
lake build >logs/build.txt 2>&1 || { tail -n 40 logs/build.txt; exit 1; }
tail -n 4 logs/build.txt
lake env lean tools/Audit.lean >logs/axioms.txt 2>&1 || { cat logs/axioms.txt; exit 1; }
lake env lean tools/Statements.lean >logs/statements.txt 2>&1 || { cat logs/statements.txt; exit 1; }
python3 tools/check_audit.py
