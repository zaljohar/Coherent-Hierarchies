#!/usr/bin/env bash
# Run after the clean Lean replay and semantic audits.
set -euo pipefail
cd "$(dirname "$0")/../.."
repo=${GITHUB_REPOSITORY:-zaljohar/Coherent-Hierarchies}
sha=${GITHUB_SHA:-$(git rev-parse HEAD 2>/dev/null || echo main)}
npm ci --prefix scripts/proofgraph --ignore-scripts --no-audit --no-fund
node --check scripts/proofgraph/explorer.js
lake env lean --trust=0 scripts/proofgraph/Extract.lean
python3 scripts/proofgraph/generate.py --project . --rows verification/proofgraph-rows.ndjson \
  --out site --repo "$repo" --sha "$sha"
