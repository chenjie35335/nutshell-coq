#!/usr/bin/env python3
"""Recheck a completed recursive kernel report against its actual artifacts.

This audit never promotes an assertion or substitutes for running coqchk.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    before = path.stat()
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(chunk)
    after = path.stat()
    fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
    require(all(getattr(before, key) == getattr(after, key) for key in fields),
            "Artifact changed while hashing: " + str(path))
    return result.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kernel_report", type=Path)
    parser.add_argument("audit_report", type=Path)
    args = parser.parse_args()
    require(args.kernel_report.resolve() != args.audit_report.resolve(),
            "Audit output must not overwrite the kernel report")
    original = args.kernel_report.read_bytes()
    report_hash = hashlib.sha256(original).hexdigest()
    report = json.loads(original)
    require(report.get("status") == "passed"
            and type(report.get("exit_code")) is int and report["exit_code"] == 0,
            "Kernel check has not passed")
    for key, expected in (("recursive", True), ("kernel_started", True),
                          ("admit", False), ("norec", False),
                          ("changed_during_check", [])):
        require(key in report and type(report[key]) is type(expected)
                and report[key] == expected,
                "Invalid kernel report field: " + key)
    command = report["command"]
    require("-admit" not in command and "-norec" not in command,
            "Kernel command disables recursive checking")
    require(bool(report.get("targets")) and bool(report.get("artifacts")),
            "Missing kernel targets or artifact closure")
    base = Path(command[command.index("-Q") + 1]).parent
    checks = 0
    for row in report["artifacts"]:
        for field in ("source", "vo"):
            path = Path(row[field])
            if not path.is_absolute():
                path = base / path
            require(digest(path) == row[field + "_sha256"],
                    "Artifact hash mismatch: " + str(path))
            checks += 1
    for row in report.get("coqdep_reported_external_artifacts", []):
        path = Path(row["vo"])
        if not path.is_absolute():
            path = base / path
        require(digest(path) == row["vo_sha256"],
                "External artifact hash mismatch: " + str(path))
        checks += 1
    require(digest(args.kernel_report) == report_hash,
            "Kernel report changed during audit")
    audit = {
        "status": "passed",
        "kernel_report": str(args.kernel_report),
        "kernel_report_sha256": report_hash,
        "kernel_recursive": True,
        "hash_checks": checks,
        "audited_at_unix": time.time(),
        "claim": report["claim"],
        "targets": report["targets"],
        "original_completion_delta": 0,
        "IM_stage_acceptance_delta": 0,
        "audit_script_sha256": digest(Path(__file__)),
    }
    args.audit_report.parent.mkdir(parents=True, exist_ok=True)
    args.audit_report.write_text(json.dumps(audit, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(audit, ensure_ascii=False))


if __name__ == "__main__":
    main()
