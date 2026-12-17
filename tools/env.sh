#!/bin/sh
# Source from the project root. Use the private toolchain when present.
if [ -x "$PWD/.local/elan/bin/lake" ]; then
  export ELAN_HOME="$PWD/.local/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
export XDG_CACHE_HOME="$PWD/.local/cache"
export MATHLIB_CACHE_DIR="$PWD/.local/cache/mathlib"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
