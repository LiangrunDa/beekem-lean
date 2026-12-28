#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Build all formal modules, even a newly added file that is not yet imported.
lake --wfail build Proofs
lake env lean -DautoImplicit=false -DwarningAsError=true Problems/Statements.lean
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/check_axioms.lean
