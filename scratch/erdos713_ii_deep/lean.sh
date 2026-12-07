#!/usr/bin/env bash
export HOME=/c/Users/kalfa
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export PYTHONUTF8=1
export OMA_FC=/c/Users/kalfa/source/repos/open-math-agents/.oma/formal-conjectures
SCRATCH=/c/Users/kalfa/source/repos/.worktrees/erdos713-ii-deep/scratch/ii_deep
cd "$OMA_FC" || exit 2
exec lake env lean -R "$SCRATCH" "$@"
