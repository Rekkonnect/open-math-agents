#!/usr/bin/env bash
# Stage the Erdos713 parts.i lower-bound chain into the shared formal-conjectures checkout and build it.
set -uo pipefail
export HOME=/c/Users/kalfa
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export PYTHONUTF8=1
REPO=/c/Users/kalfa/source/repos/.worktrees/erdos713-ii-deep
FC=/c/Users/kalfa/source/repos/open-math-agents/.oma/formal-conjectures
cd "$FC" || exit 2
MOD=OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1
lean --run "$REPO/tools/oma_stage.lean" "$REPO" "$MOD" || exit 3
# ensure the two libraries are configured
python3 -I - <<'PY'
import sys
lib="OMAReductions"
opts="leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }"
globs='globs = ["%s.+"]' % lib
text=open("lakefile.toml",encoding="utf-8").read()
if 'name = "%s"' % lib not in text:
    text += '\n[[lean_lib]]\nname = "%s"\n%s\n%s\n' % (lib, globs, opts)
elif globs + "\n" + opts not in text:
    text = text.replace(globs + "\n", globs + "\n" + opts + "\n", 1)
open("lakefile.toml","w",encoding="utf-8").write(text)
PY
time lake build "$MOD"
