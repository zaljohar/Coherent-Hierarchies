#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
# L1: pinned Lean, checked manifest and reproducible source digest.
lean --version | tee verification/toolchain.log
grep -q '4.24.0' verification/toolchain.log
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.24.0'
test -s lake-manifest.json
expected_mathlib=$(python3 -c 'import json; print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"]=="mathlib"))')
actual_mathlib=$(git -C .lake/packages/mathlib rev-parse HEAD)
test "$expected_mathlib" = "$actual_mathlib"
printf 'mathlib commit: %s\n' "$actual_mathlib" | tee -a verification/toolchain.log
{ find StrictHomogeneity scripts -type d -name node_modules -prune -o -type f \( -name '*.lean' -o -name '*.py' -o -name '*.sh' -o -name '*.txt' -o -name '*.html' -o -name '*.js' -o -name '*.css' -o -name '*.svg' -o -name '*.json' \) -print0; printf '%s\0' lean-toolchain lake-manifest.json lakefile.toml StrictHomogeneity.lean FinalAudit.lean; } | sort -z | xargs -0 sha256sum > verification/source-sha256.txt
# The generated project replay must cover every shipped source module.
diff -u <(find StrictHomogeneity -maxdepth 1 -name '*.lean' -printf '%f\n' | sed 's/\.lean$//' | sort) <(sort scripts/modules.txt)
echo 'PASS L1 — pinned source and toolchain' | tee verification/integer-locks.txt
# L2: replay all sources (unless main verifier has just done so)
if [[ "${1:-}" != "--after-replay" ]]; then
  # Eliminate stale project declarations; keep only the pinned dependency cache.
  rm -rf .lake/build/lib/lean/StrictHomogeneity
  rm -f .lake/build/lib/lean/StrictHomogeneity.olean .lake/build/lib/lean/StrictHomogeneity.ilean
  bash scripts/verify.sh | tee verification/replay-current.txt
fi
diff -u scripts/modules.txt <(sed -n 's/^Checking //p' verification/replay-current.txt)
grep -q 'PASS: endpoint axiom allowlist, source and log audit.' verification/replay-current.txt
# Require actual replay evidence for every new theorem module.
for m in IntegerHierarchy IntegerObstruction IntegerAudits IntegerOrdinals IntegerOrdinalAudits; do
  test -f "verification/$m.log"
  ! grep -E 'error:|sorryAx|declaration uses .sorry.' "verification/$m.log"
done
echo 'PASS L2 — trust-zero project source replay' | tee -a verification/integer-locks.txt
# L3: separately authored statement lock.
lake env lean --trust=0 scripts/FrozenInteger.lean 2>&1 | tee verification/frozen-integer.log
echo 'PASS L3 — frozen endpoint' | tee -a verification/integer-locks.txt
# L4: axiom closure and source scan.
python3 scripts/audit.py | tee verification/axiom-audit-current.txt
echo 'PASS L4 — transitive axiom allowlist' | tee -a verification/integer-locks.txt
# L5: mutation/negative control, not an alternate Lean kernel.
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cat > "$tmp" <<'NEG'
import StrictHomogeneity.IntegerAudits
example : False := True.intro
NEG
if lake env lean --trust=0 "$tmp" > verification/negative-control.txt 2>&1; then
  echo 'FAIL: invalid proof accepted'; exit 1
fi
grep -q 'Type mismatch' verification/negative-control.txt
cat > "$tmp" <<'NEG'
import StrictHomogeneity.IntegerOrdinalAudits
open StrictHomogeneity.RealEmpty.IntegerHierarchy
example {M : Type} (D : Data M) (i : ℤ) (x : D.Tier i)
    (h : D.WellOrdered (D.F x.val)) :
    Infinite {u : D.Tier i // D.E i u x} :=
  D.coherent_ordinal_finite i x h
NEG
if lake env lean --trust=0 "$tmp" > verification/negative-ordinal-control.txt 2>&1; then
  echo 'FAIL: finite-to-infinite mutation accepted'; exit 1
fi
grep -q 'Type mismatch' verification/negative-ordinal-control.txt
echo 'PASS L5 — malformed proof and finite-to-infinite mutation rejected' | tee -a verification/integer-locks.txt
ns=StrictHomogeneity.RealEmpty.IntegerHierarchy
for i in {1..7}; do
  grep -F "PASS $ns.auditD$i " verification/axiom-audit-current.txt
done | tee verification/semantic-audits.txt
for i in {1..7}; do
  grep -F "PASS $ns.auditO$i " verification/axiom-audit-current.txt
done | tee verification/ordinal-semantic-audits.txt
test "$(wc -l < verification/semantic-audits.txt)" = 7
test "$(wc -l < verification/ordinal-semantic-audits.txt)" = 7
grep -E "PASS $ns.hostile_(unique_empty|global_automorphism|omega_order|weak_linearity|ambient_ordinal_collection) " verification/axiom-audit-current.txt | tee verification/adversarial-audits.txt
test "$(wc -l < verification/adversarial-audits.txt)" = 5
lake env lean --trust=0 scripts/IntegerGraph.lean
python3 scripts/graph.py | tee verification/graph-summary.txt
bash scripts/proofgraph/build.sh | tee verification/interactive-graph-audit.txt

sha256sum -c verification/source-sha256.txt > verification/source-digest-check.txt

