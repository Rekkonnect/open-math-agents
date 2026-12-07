#!/usr/bin/env bash
export HOME=/c/Users/kalfa
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export PYTHONUTF8=1
cd /c/Users/kalfa/source/repos/open-math-agents/.oma/formal-conjectures || exit 2
powershell -NoProfile -File /c/Users/kalfa/source/repos/.worktrees/erdos713-ii-deep/scratch/ii_deep/sync.ps1 >/dev/null || exit 3
exec lake env lean "ThetaDev/$1"
