#!/usr/bin/env bash
set -uo pipefail
export HOME=/c/Users/kalfa
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export PYTHONUTF8=1
REPO=/c/Users/kalfa/source/repos/.worktrees/erdos713-ii-deep
FC=/c/Users/kalfa/source/repos/open-math-agents/.oma/formal-conjectures
cd "$FC" || exit 2
MOD=OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1
lean --run "$REPO/tools/oma_stage.lean" "$REPO" "$MOD" || exit 3
time lake build "$MOD"
