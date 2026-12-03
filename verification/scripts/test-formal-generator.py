#!/usr/bin/env python3
"""Kernel-check a counterexample to a generated invalid-output assertion.

Only the definition prefix is imported: no admitted generator endpoint is used.
This test catches accidental fixed-zero invalid semantics and dropped choices.
"""
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
V = ROOT / "verification"
TOOL = V / "firrtl2coq"
BUILD = V / "build/formal-regression"
BUILD.mkdir(parents=True, exist_ok=True)
binary = TOOL / "src/ocaml/_build/default/bin/main_lo.exe"
fixture = TOOL / "src/ocaml/test/fixtures/formal-invalid.lo.fir"
raw = BUILD / "GeneratedFormalInvalid.v"
ids = BUILD / "identifiers.tsv"
commands = []


def run(command, log=None):
    commands.append([str(arg) for arg in command])
    if log:
        with log.open("w") as stream:
            subprocess.run(command, check=True, stdout=stream, stderr=subprocess.STDOUT)
    else:
        subprocess.run(command, check=True)


run([binary, "--formal", fixture, raw, ids])
text = raw.read_text()
assert text.count("Admitted.") == 1
assert "forall choices inputs result" in text
assert "generated_lo_run choices inputs" in text
assert "lo_assumptions_along choices inputs" in text
prefix = text.partition("Lemma lo_assert_")[0]
assert "Admitted." not in prefix
(BUILD / "GeneratedFormalInvalidModel.v").write_text(prefix)
clock = next(int(line.split("\t")[0]) for line in ids.read_text().splitlines()
             if line.endswith("\tFormalInvalid:clock"))
template = V / "proof/regression/FormalInvalidRegression.v.in"
proof = template.read_text().replace("@CLOCK_ID@", str(clock))
assert "@CLOCK_ID@" not in proof
(BUILD / "FormalInvalidRegression.v").write_text(proof)
flags = ["-Q", TOOL / "lib/simplssrlib", "simplssrlib",
         "-Q", TOOL / "lib/nbits", "nbits", "-R", TOOL / "src", "firrtl",
         "-Q", BUILD, "FormalRegression"]
for name in ("GeneratedFormalInvalidModel", "FormalInvalidRegression"):
    run(["coqc", "-w", "-all", *flags, BUILD / (name + ".v")],
        BUILD / (name + ".log"))
assumptions = (BUILD / "FormalInvalidRegression.log").read_text()
assert "Closed under the global context" in assumptions
run(["coqchk", "-silent", *flags, "FormalRegression.FormalInvalidRegression"],
    BUILD / "kernel.log")
report = {
    "status": "passed",
    "scope": "generated small invalid-output circuit; not NutCore assertion completion",
    "theorem": "generated_formal_endpoint_is_not_universally_true",
    "new_axioms": [],
    "generated_prefix_has_admissions": False,
    "commands": commands,
    "sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
               for path in [fixture, template, TOOL / "src/ocaml/lib/coqgen_lo.ml",
                            *sorted((TOOL / "src").glob("LoFormal*.v"))]},
}
(V / "reports/formal-generator-regression.json").write_text(json.dumps(report, indent=2) + "\n")
print("Formal generator regression passed, including recursive kernel checking")
