#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 tools/beekem-ppt/prepare.py
lake exe cache get
