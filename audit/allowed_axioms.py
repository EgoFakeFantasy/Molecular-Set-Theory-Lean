"""Check each reported theorem's transitive dependencies against Lean's standard logical axioms."""
import re
import sys
from pathlib import Path
text=Path(sys.argv[1]).read_text()
allowed={"propext","Classical.choice","Quot.sound"}
decl=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
if not decl:
    raise SystemExit("No axiom reports found")
for name, raw in decl:
    bad=set(filter(None,(s.strip() for s in raw.split(","))))-allowed
    if bad: raise SystemExit(f"{name}: unexpected dependencies {bad}")
print(f"Checked {len(decl)} transitive reports against {sorted(allowed)}")
