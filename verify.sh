#!/usr/bin/env bash
# Rebuild in a temporary tree, even if a previous build is present.
set -euo pipefail
cd "$(dirname "$0")"
case "${1-}" in
  ""|--local-exports) ;;
  *) echo 'Usage: bash verify.sh [--local-exports]' >&2; exit 2 ;;
esac
if (( $# > 1 )); then exit 2; fi
work=$(mktemp -d)
finish() {
  code=$?
  if [[ $code != 0 ]]; then echo "FAIL Doubled327.upperBound" >&2; fi
  rm -rf -- "$work"
}
trap finish EXIT
cp -R D327 Challenge.lean Solution.lean comparator.json lakefile.toml lake-manifest.json \
   lean-toolchain scripts "$work/"
cd "$work"
python3 scripts/audit.py sources
bash scripts/replay.sh "$@"
python3 scripts/audit.py export
echo 'PASS Doubled327.upperBound'
