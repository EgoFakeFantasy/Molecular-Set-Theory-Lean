#!/bin/sh
set -eu
base=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT INT TERM
cp -R "$base/MST" "$work/"
cp "$base/MST.lean" "$base/lean-toolchain" "$base/lakefile.toml" "$base/lake-manifest.json" "$base/audit/Axioms.lean" "$work/"
cd "$work"
lean --version
lake build
if grep -Enw 'sorry|admit|axiom|unsafe' MST/*.lean MST.lean; then exit 1; fi
lake env lean Axioms.lean > axioms.log
cat axioms.log
python3 "$base/audit/allowed_axioms.py" axioms.log
if grep -q -E 'sorryAx|^error:' axioms.log; then exit 1; fi
lake env lean --stdin < "$base/audit/All.lean"
python3 "$base/scripts/replay.py" MST
lake env leanchecker --fresh -v MST
echo VERIFIED
