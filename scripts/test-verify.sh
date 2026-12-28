#!/usr/bin/env bash
# Exercise the real gate on an isolated, Std-only fixture. Never edit the user's proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d "${TMPDIR:-/tmp}/lean-verify.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work"/{Proofs,Problems,scripts}
cp scripts/{verify.sh,check_axioms.lean} "$work/scripts"
cp lean-toolchain "$work"
cd "$work"
cat > lakefile.toml <<'LAKE'
name = "GateTest"
[[lean_lib]]
name = "Proofs"
globs = ["Proofs", "Proofs.+"]
LAKE
printf 'module\npublic import Proofs.Sample\n' > Proofs.lean
printf 'module\nimport Proofs\nexample : True := accepted\n' > Problems/Statements.lean
sample() {
  printf 'module\npublic import Std\npublic section\n%s\n' "$1" > Proofs/Sample.lean
}
reject() {
  if scripts/verify.sh > result.log 2>&1 || ! grep -Fq "$2" result.log; then
    cat result.log
    echo "Unexpected verification result for $1" >&2
    exit 1
  fi
  echo "Rejected $1"
}
sample 'theorem accepted : True := by trivial'
scripts/verify.sh
sample 'theorem accepted : True := by sorry'
reject sorry sorry
sample 'theorem accepted : True := by admit'
reject admit sorry
sample 'private axiom invented : True
theorem accepted : True := invented'
reject 'custom axiom' 'forbidden axioms'
sample 'set_option warn.sorry false in
theorem accepted : True := sorryAx True false'
reject 'direct sorryAx' 'sorryAx'
sample 'theorem accepted (h : False) : True := False.elim h'
reject 'changed statement' 'Problems/Statements.lean:'
sample 'theorem accepted : True := by trivial'
printf 'module\npublic theorem forgotten : True := by trivial\n' > Proofs/Forgotten.lean
reject 'unimported file' 'missing from the imports'
