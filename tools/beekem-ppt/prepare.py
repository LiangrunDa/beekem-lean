"""Install the two pinned Lean source trees without invoking a package update."""

from __future__ import annotations

import hashlib
import io
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "vendor/beekem-cslib.tar.gz"
DIGEST = "977cee34787009c03f5f716d34d9cf5d6ffb2d7e7456ed00d372bf973e961032"
DEST = ROOT / ".lake/beekem-ppt"
BASIC = "cslib-frontier/CslibFrontier/Crypto/Negligible/Basic.lean"


def prepare() -> None:
    data = ARCHIVE.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise SystemExit(f"Unexpected contents of {ARCHIVE}")
    pending = []
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for entry in archive:
            name = Path(entry.name)
            if not entry.isfile() or name.is_absolute() or ".." in name.parts:
                raise SystemExit(f"Unexpected archive member {entry.name}")
            content = archive.extractfile(entry).read()
            if entry.name == BASIC:
                # Lean 4.37.1 reports the primed synonym as deprecated.
                old = b"pow_le_pow_left' (by exact_mod_cast hn)"
                if content.count(old) != 1:
                    raise SystemExit("Expected exactly one use of the deprecated lemma")
                note = b"-- Local edit for Lean 4.37.1: use the current lemma name.\n"
                content = note + content.replace(old, b"pow_le_pow_left (by exact_mod_cast hn)")
            dest = DEST / name
            if dest.exists():
                if dest.read_bytes() != content:
                    raise SystemExit(f"Unexpected local edits in {dest}. Move them aside before setup.")
            else:
                pending.append((dest, content))
    for dest, content in pending:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as out:
            out.write(content)
    print(f"CSLib sources checked, {len(pending)} files installed")


if __name__ == "__main__":
    prepare()
