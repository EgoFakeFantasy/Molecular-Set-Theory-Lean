#!/bin/sh
set -eu
# Dependencies are locked by lake-manifest.json. Fetch *only* imported mathlib artifacts
# if absent: lake exe cache get <module> ... . A dependency cache contains no project proof.
base=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$base"
lake build MSTMath
if grep -Enw 'sorry|admit|axiom|unsafe' MSTMath/*.lean MSTMath.lean; then exit 1; fi
log=$(mktemp)
trap 'rm -f "$log"' EXIT INT TERM
lake env lean Axioms.lean > "$log"
cat "$log"
python3 ../audit/allowed_axioms.py "$log"
(echo "import MSTMath"; cat ../audit/All.lean) | lake env lean --stdin
python3 ../scripts/replay.py MSTMath
# LeanChecker.replayFromFresh imports the indicated module
# and replays env.constants.map₁ against a newly created empty environment.
# The root imports the complete package, including its transitive dependencies.
lake env leanchecker --fresh -v MSTMath
echo "EXTENDED VERIFIED"
