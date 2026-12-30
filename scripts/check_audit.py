#!/usr/bin/env python3
"""Validate Lean audit output against the historical declaration list."""
from pathlib import Path
import csv, re, sys
root = Path(__file__).resolve().parents[1]
with (root / "docs" / "axioms-reference.csv").open(encoding="utf-8-sig") as handle:
    expected = {r["name"] for r in csv.DictReader(handle)}
out = Path(sys.argv[1]).read_text(encoding="utf-8-sig")
matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out)
noaxioms = re.findall(r"'([^']+)' does not depend on any axioms", out)
observed = {name for name, _ in matches} | set(noaxioms)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in matches:
    bad = {x.strip() for x in ax.split(",") if x.strip()} - allowed
    if bad:
        raise SystemExit(f"{name}: unexpected axioms {sorted(bad)}")
if expected - observed:
    raise SystemExit(f"Missing declarations: {sorted(expected-observed)}")
if re.search(r"(?i)\b(error:|declaration uses 'sorry'|sorryAx)", out):
    raise SystemExit("Lean error or sorryAx warning")
print(f"PASS: {len(expected)} expected declarations; allowed standard axioms only")
