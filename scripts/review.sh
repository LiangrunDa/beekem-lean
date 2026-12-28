#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
./scripts/verify.sh
lake env python3 scripts/check-draft.py Problems/Review.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Problems/Revised.lean
