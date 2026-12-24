#!/usr/bin/env bash
# Run only in a clean copy of the project. All intermediate files stay in that copy.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export LEAN_ABORT_ON_PANIC=1
ulimit -s 65536
test "$(lean --githash)" = f0762daa887268d43a6198ba4c4eed7f8e3ad59b
test ! -e .lake
echo "Building the Challenge and the full Solution from source"
lake build Challenge Solution >build.log 2>&1 || { tail -c 3000 build.log >&2; exit 1; }
tail -1 build.log
echo "Exporting both declarations with the pinned Comparator targets"
mapfile -t targets <scripts/export-targets.txt
for m in Challenge Solution; do
  lake env leanexport "$m" -- "${targets[@]}" >"$m.ndjson"
done
printf 'import Solution\n#print axioms Doubled327.upperBound\n' >Audit.lean
lake env lean Audit.lean | tee closure.log
grep -Fxq "'Doubled327.upperBound' depends on axioms: [propext, Classical.choice, Quot.sound]" closure.log
echo "Comparing statements, checking the axiom allowlist and replaying the proof in Lean"
args=()
if [[ "${1-}" == --local-exports ]]; then
  echo "Local mode selected. Comparator reads only exports and runs the kernel without Bubblewrap."
  args+=(--inadvisably-no-sandbox)
fi
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson "${args[@]}" --json >report.json || { tail -c 3000 report.json >&2; exit 1; }
python3 - <<'PY'
import json
with open("report.json") as f:
    result = json.load(f)
r = result["report"]
if (result["judgement"] != "accepted" or
    r["compare_statements"]["comparator"]["judgement"] != "success" or
    r["check_axioms"]["judgement"] != "success" or
    r["kernel_reports"]["Lean default"]["judgement"] != "success"):
    raise SystemExit("Comparator did not verify every required step")
PY
