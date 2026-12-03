#!/usr/bin/env python3
"""Translate the exact Low FIRRTL, retain a baseline, and inventory obligations."""
import gzip
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
V = ROOT / "verification"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(*args, cwd=ROOT):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()


def main():
    tool = V / "firrtl2coq"
    binary = tool / "src/ocaml/_build/default/bin/main_lo.exe"
    with tempfile.TemporaryDirectory(dir=V) as tmp:
        raw = Path(tmp) / "NutCore.v"
        subprocess.run([str(binary), "--formal", str(V / "NutCore.lo.fir"), str(raw),
                        str(V / "reports/identifiers.tsv")], check=True)
        baseline = raw.read_bytes()
    output = V / "NutCore.v"
    if output.exists():
        previous = output.read_bytes()
        # Regeneration after a tool change must not discard completed proofs.
        if previous != baseline and b"Proof." in previous:
            raise SystemExit("Output contains proofs; transport them before regeneration")
    output.write_bytes(baseline)
    (V / "baseline").mkdir(exist_ok=True)
    with (V / "baseline/NutCore.v.gz").open("wb") as stream:
        with gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0) as gz:
            gz.write(baseline)
    text = baseline.decode()
    prefix, separator, _ = text.partition("Lemma lo_assert_")
    if not separator:
        raise SystemExit("No generated assertion theorems")
    (V / "proof/NutCoreModel.v").write_text(prefix)
    statements = []
    modules = []
    for line_no, line in enumerate((V / "NutCore.lo.fir").read_text().splitlines(), 1):
        if line.startswith("  module "):
            modules.append(line.split()[1])
        match = re.match(r'\s+(assert|assume)\(.*\) : (\S+) @\[(.*)\]$', line)
        if match:
            statements.append(dict(index=len(statements), kind=match[1], label=match[2],
                                   source=match[3], firrtl_line=line_no))
    assert modules == ["NutCore"], modules
    theorems = re.findall(r"^Lemma (\w+)_valid :", text, re.M)
    assertions = [s for s in statements if s["kind"] == "assert"]
    assert len(theorems) == len(assertions)
    properties = {}
    for name, kind, label, index in re.findall(
            r"^Definition (lo_(assert|assume)_(.*?)_(\d+)) .*: Prop :=", text, re.M):
        key = kind, label
        assert key not in properties, key
        properties[key] = (name, int(index))
    assert len(properties) == len(statements)
    for record in statements:
        name, generated_index = properties[record["kind"], record["label"]]
        record["generated_index"] = generated_index
        record["property"] = name
        if record["kind"] == "assert":
            assert name in theorems, name
            record.update(theorem=name + "_valid", status="unproved")
    report = {
        "source_revision": git("rev-parse", "HEAD"),
        "source_diff_sha256": hashlib.sha256(subprocess.check_output(["git", "diff"])).hexdigest(),
        "reference_revision": git("rev-parse", "HEAD", cwd=ROOT / "riscv-spec-core"),
        "reference_diff_sha256": hashlib.sha256(subprocess.check_output(
            ["git", "diff"], cwd=ROOT / "riscv-spec-core")).hexdigest(),
        "tool_revision": git("rev-parse", "HEAD", cwd=tool),
        "generator_sha256": digest(tool / "src/ocaml/lib/coqgen_lo.ml"),
        "source_files": {
            str(p.relative_to(ROOT)): digest(p)
            for directory in (ROOT / "src/main/scala", ROOT / "riscv-spec-core/src/main/scala",
                              ROOT / "difftest/src/main/scala")
            for p in sorted(directory.rglob("*.scala"))
        },
        "build_files": {name: digest(ROOT / name) for name in ("build.sc", ".mill-version")},
        "semantic_files": {name: digest(tool / "src" / name) for name in
                           ("LoCircuit.v", "LoVerification.v", "Firrtl_with_implicit_widths.v",
                            "LoFormalExpr.v", "LoFormalCircuit.v", "LoFormalVerification.v")},
        "low_firrtl_sha256": digest(V / "NutCore.lo.fir"),
        "chisel_annotations_sha256": digest(V / "source/NutCore.anno.json"),
        "generated_sha256": hashlib.sha256(baseline).hexdigest(),
        "model_prefix_sha256": digest(V / "proof/NutCoreModel.v"),
        "assertions": len(assertions),
        "assumptions": len(statements) - len(assertions),
        "semantics": "LoFormalCircuit.run_circuit over LoCircuit states; forall invalid choices",
        "nonvacuity": "not yet established for the full NutCore model",
        "obligations": statements,
    }
    (V / "reports/generation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"Generated {len(assertions)} assertions and {report['assumptions']} assumptions")


if __name__ == "__main__":
    main()
