#!/usr/bin/env python3
"""Only an original assertion's single Admitted line may differ from baseline."""
import difflib
import gzip
import json
import re
import argparse
from pathlib import Path

V = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--require-complete", action="store_true")
args = parser.parse_args()
baseline = gzip.decompress((V / "baseline/NutCore.v.gz").read_bytes()).decode().splitlines()
actual = (V / "NutCore.v").read_text().splitlines()
if len(baseline) != len(actual):
    raise SystemExit("Generated file line count changed")
changed = []
for index, (old, new) in enumerate(zip(baseline, actual)):
    if old == new:
        continue
    if old != "Admitted." or index == 0 or not baseline[index - 1].startswith("Lemma lo_assert_"):
        raise SystemExit(f"Forbidden generated edit at line {index + 1}")
    if not re.fullmatch(r"Proof\. exact [A-Za-z_][\w.]*\. Qed\.", new):
        raise SystemExit(f"Expected a proof invocation at line {index + 1}")
    changed.append(index + 1)
prefix = "\n".join(baseline).partition("Lemma lo_assert_")[0]
if (V / "proof/NutCoreModel.v").read_text() != prefix:
    raise SystemExit("Proof model differs from the exact generated definition prefix")
remaining = actual.count("Admitted.")
print(json.dumps({"allowed_proof_replacements": changed, "remaining_admissions": remaining}))
if args.require_complete and remaining:
    raise SystemExit(f"Incomplete: {remaining} original assertions still admitted")
