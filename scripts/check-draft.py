#!/usr/bin/env python3
"""Check one selected Lean file and its Scratch dependencies after building Proofs."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("target", type=Path, nargs="?", default=Path("Problems/Review.lean"))
args = parser.parse_args()
target = args.target.resolve().relative_to(root)
os.chdir(root)
if target.suffix != ".lean":
    parser.error("expected a Lean source file")

seen, active = set(), set()
def check(path, dest, env):
    if path in seen:
        return
    if path in active:
        raise SystemExit(f"cyclic import at {path}")
    active.add(path)
    for mod in re.findall(r"^(?:public\s+)?import\s+(Scratch\.[\w.]+)", path.read_text(), re.M):
        check(Path(*mod.split(".")).with_suffix(".lean"), dest, env)
    output = (dest / path).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    print(f"Checking {path}", flush=True)
    result = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                             "-o", output, path], env=env)
    if result.returncode:
        raise SystemExit(result.returncode)
    active.remove(path)
    seen.add(path)

with tempfile.TemporaryDirectory(prefix="beekem-check-") as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")
    check(target, Path(tmp), env)
print(f"Checked {len(seen)} files including {target}.")
