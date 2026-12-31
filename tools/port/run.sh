#!/usr/bin/env bash
# Build the pushed state of a branch in Actions, wait, and list what fails.
#
#   run.sh BRANCH SOURCE_DIR OUT_DIR full            everything
#   run.sh BRANCH SOURCE_DIR OUT_DIR FILE.lean...    only these files (paths in the repo)
#
# Writes OUT_DIR/RUN.log and OUT_DIR/RUN.errors. Run it in the background: it waits.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
branch=$1 src=$2 out=$3; shift 3
mkdir -p "$out"; cd "$here"
if [ "$1" = full ]; then
  url=$(gh workflow run build.yml --ref "$branch" -f scope=full -f resume=true -f minutes=180)
else
  targets=$(printf '%s\n' "$@" | sed 's/\.lean$//; s,/,.,g' | tr '\n' ' ' | sed 's/ *$//')
  url=$(gh workflow run build.yml --ref "$branch" -f scope=custom -f resume=true -f minutes=40 -f targets="$targets")
fi
run=${url##*/}; echo "$url"; sleep 5
until [ "$(gh run view "$run" --json status --jq .status 2>/dev/null)" = completed ]; do sleep 20; done
sleep 3; gh run view "$run" --json conclusion --jq .conclusion
gh run view "$run" --log > "$out/$run.log"
python3 -I "$here/errors.py" "$out/$run.log" "$src" > "$out/$run.errors"
summary=$(grep -aoE '\| (full|custom) \|.*' "$out/$run.log" | tail -1 || true)
if [ -n "$summary" ]; then echo "$summary"; fi
if [ "$1" = full ]; then python3 -I "$here/status.py" "$out/$run.errors" "$src" "$summary"
else grep '^######' "$out/$run.errors" || true; tail -1 "$out/$run.errors"; fi
echo "errors: $out/$run.errors"
