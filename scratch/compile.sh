#!/usr/bin/env bash
export HOME=/c/Users/kalfa
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
cd /c/Users/kalfa/source/repos/open-math-agents/.oma/formal-conjectures || exit 1
for f in "$@"; do
  echo "=== $f"
  timeout 1800 lake env lean "$f" 2>&1 | tail -25
  echo "EXIT=${PIPESTATUS[0]}"
done
