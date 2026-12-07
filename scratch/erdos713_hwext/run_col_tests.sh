#!/usr/bin/env bash
cd /c/Users/kalfa/source/repos/.worktrees/erdos713-hwext
for cfg in "2 col:1,3" "2 col:2,3" "2 col:3,3" "2 spread:9" "3 col:1,9" "3 col:2,3" "3 col:3,1" "3 spread:9"; do
  timeout 260 python -u scratch/erdos713_hwext/sat_one.py $cfg || echo "TIMEOUT/ERR $cfg"
done
