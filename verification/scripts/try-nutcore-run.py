#!/usr/bin/env python3
"""One controlled execution of the *actual* extracted formal NutCore runner.

This is diagnostic, never a Coq execution witness or an assertion proof.  The
input and policy definitions live in NutCoreExecutionWitness.v.  Extraction uses
arbitrary-precision Zarith for nat/N/Z; there is no 64-bit arithmetic shortcut.
No runner/model/assumption definition is rewritten.  A timeout stops this one
attempt and is reported without automatically retrying another sample.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shlex
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
V = ROOT / "verification"
TOOL = V / "firrtl2coq"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def structural_preflight():
    source = (V / "proof/NutCoreModel.v").read_text()
    statements = re.findall(r"^Definition lo_module_0_stmt_\d+ .* := (.*)\.$", source, re.M)
    kinds = {}
    for statement in statements:
        kind = re.match(r"\(@(\w+)", statement)[1]
        kinds[kind] = kinds.get(kind, 0) + 1
    # The exact key counts are independently remeasured by static-keys.py and
    # the kernel-certified NutCoreStatic.v. Here these are complexity estimates.
    declared_keys = 59132
    driver_keys = 59082
    return {
        "statement_count": len(statements), "statement_kinds": kinds,
        "unique_key_comparisons_if_source_audit_counts_hold":
            declared_keys * (declared_keys - 1) // 2 + driver_keys * (driver_keys - 1) // 2,
        "complexity_note": "The unchanged runner uses quadratic list uniq and linear known-key membership; empty traces still settle all initial combinational actions.",
        "is_execution_evidence": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="extract proved-equivalent cached evaluator")
    parser.add_argument("--mode", choices=("empty", "reset"), default="empty")
    parser.add_argument("--timeout", type=float, default=300.0, help="one native runner attempt, seconds")
    parser.add_argument("--memory-gib", type=int, default=24)
    parser.add_argument("--stack-mib", type=int, default=256)
    parser.add_argument("--resume-build", type=Path, help="reuse an extraction after a terminal build failure; never rerun an existing actual-run stage")
    parser.add_argument("--split-model", action="store_true", help="compile unchanged 128-statement bodies in separate OCaml modules")
    parser.add_argument("--monolithic-model", dest="split_model", action="store_false", help="reproduce the known huge-module compiler-stack bottleneck")
    parser.set_defaults(split_model=True)
    parser.add_argument("--build-only", action="store_true")
    args = parser.parse_args()
    build = args.resume_build or V / "build" / ("nutcore-run-" + time.strftime("%Y%m%d-%H%M%S"))
    if not build.is_absolute():
        build = ROOT / build
    if not args.resume_build:
        build.mkdir(parents=True, exist_ok=False)
    lock = (V / "build/nutcore-run.lock").open("a+")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    report = {
        "status": "preparing", "mode": args.mode, "fast": args.fast, "build": str(build.relative_to(ROOT)),
        "coq_witness": "not established", "kernel_verified_execution": False,
        "timeout_seconds": args.timeout, "memory_limit_gib": args.memory_gib,
        "structural_preflight": structural_preflight(), "stages": [],
        "sources": {str(p.relative_to(ROOT)): sha(p) for p in [
            V / "proof/NutCoreModel.v", V / "proof/NutCoreExecutionWitness.v",
            V / "proof/FastLoEvaluation.v",
            TOOL / "src/LoCircuit.v", TOOL / "src/LoFormalExpr.v", TOOL / "src/LoFormalCircuit.v"]},
    }
    report_path = build / "report.json"
    if args.resume_build:
        previous = json.loads(report_path.read_text())
        if previous["sources"] != report["sources"] or previous["mode"] != args.mode or previous.get("fast", False) != args.fast:
            raise SystemExit("Resume rejected: source identities or input mode changed")
        if any(stage["stage"] == "actual-run" for stage in previous["stages"]):
            raise SystemExit("Resume rejected: this report already contains its one actual-run attempt")
        report = previous
        report["status"] = "resuming_terminal_build_failure"
    report["compiler_versions"] = {
        "coqc": subprocess.check_output(["coqc", "--version"], text=True).strip(),
        "ocamlopt": subprocess.check_output(["ocamlopt", "-version"], text=True).strip(),
    }
    report["stack_limit_mib"] = args.stack_mib
    report["timeout_seconds"] = args.timeout
    report["memory_limit_gib"] = args.memory_gib
    report["diagnostic_script_sha256"] = sha(Path(__file__).resolve())
    snapshot = build / ("diagnostic-script-" + report["diagnostic_script_sha256"][:12] + ".py")
    snapshot.write_bytes(Path(__file__).resolve().read_bytes())

    def save():
        report_path.write_text(json.dumps(report, indent=2) + "\n")

    def invoke(label, command, timeout=600.0, limited=False):
        attempt = 1 + sum(stage["stage"] == label for stage in report["stages"])
        stem = label if attempt == 1 else label + "-" + str(attempt)
        log = build / (stem + ".log")
        timing = build / (stem + ".time")
        stage = {"stage": label, "command": list(map(str, command)), "status": "running",
            "controller_source_sha256": report["diagnostic_script_sha256"]}
        report["stages"].append(stage)
        save()
        print(label + ": " + str(log), flush=True)
        started = time.monotonic()

        def limits():
            _, stack_hard = resource.getrlimit(resource.RLIMIT_STACK)
            desired_stack = args.stack_mib * 1024 ** 2
            if stack_hard != resource.RLIM_INFINITY:
                desired_stack = min(desired_stack, stack_hard)
            resource.setrlimit(resource.RLIMIT_STACK, (desired_stack, stack_hard))
            if limited:
                cap = args.memory_gib * 1024 ** 3
                resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

        with log.open("w") as output:
            process = subprocess.Popen(["/usr/bin/time", "-v", "-o", str(timing)] + list(map(str, command)),
                cwd=ROOT, stdout=output, stderr=subprocess.STDOUT,
                start_new_session=True, preexec_fn=limits)
            stage["pid"] = process.pid
            save()
            try:
                process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                # Kill the timed child, leaving GNU time alive to reap it and
                # report CPU/RSS. Killing the complete group loses that report.
                children_file = Path(f"/proc/{process.pid}/task/{process.pid}/children")
                children = children_file.read_text().split() if children_file.exists() else []
                if children:
                    for child in children:
                        try:
                            os.kill(int(child), signal.SIGTERM)
                        except ProcessLookupError:
                            pass
                else:
                    os.killpg(process.pid, signal.SIGTERM)
                    stage["resource_collection_note"] = "No separate timed child found; process group terminated."
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                stage["status"] = "timeout"
            else:
                stage["status"] = "passed" if process.returncode == 0 else "failed"
            stage["exit_code"] = process.returncode
        stage["elapsed_seconds"] = round(time.monotonic() - started, 3)
        stage["log"] = str(log.relative_to(ROOT))
        stage["resource_log"] = str(timing.relative_to(ROOT))
        save()
        return stage

    flags = ["-q", "-w", "-all", "-Q", str(TOOL / "lib/simplssrlib"), "simplssrlib",
        "-Q", str(TOOL / "lib/nbits"), "nbits", "-R", str(TOOL / "src"), "firrtl",
        "-Q", str(V / "proof"), "NutProof"]
    if not args.resume_build and invoke("coq-setup", ["coqc", *flags, V / "proof/NutCoreExecutionWitness.v"])["status"] != "passed":
        report["status"] = "setup_failed"
        save()
        return 1
    extraction = build / "ExtractNutCoreRun.v"
    runner_empty = "nut_try_fast_empty" if args.fast else "nut_try_empty"
    runner_reset = "nut_try_fast_reset" if args.fast else "nut_try_reset"
    extraction.write_text(
        "From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlZBigInt.\n"
        "From NutProof Require Import NutCoreExecutionWitness.\n"
        "Extraction Language OCaml.\n"
        f"Extraction NoInline {runner_empty} {runner_reset}.\n"
        'Time Extraction "' + str(build / "NutCoreRun.ml") + '" ' + runner_empty + ' ' + runner_reset + '.\n')
    if not args.resume_build and invoke("coq-extract", ["coqc", *flags, extraction])["status"] != "passed":
        report["status"] = "extraction_failed"
        save()
        return 1
    generated = (build / "NutCoreRun.ml").read_text()
    report["extraction_artifacts"] = {name: sha(build / name) for name in ("NutCoreRun.ml", "NutCoreRun.mli")}
    # Guard against eager module-initialization execution of a unit entrypoint.
    for name in (runner_empty, runner_reset):
        if not re.search(r"let\s+" + name + r"\s+[^=\n]+\s*=", generated):
            report["status"] = "unexpected_extraction_entrypoint"
            save()
            return 1
    driver = build / "main.ml"
    driver.write_text('''let () =
  Printexc.record_backtrace true;
  Printf.printf "running actual formal runner\\n%!";
  let started = Unix.gettimeofday () in
  try
    match NutCoreRun.''' + ('nut_try_fast_' if args.fast else 'nut_try_') + args.mode + ''' () with
    | Some _ -> Printf.printf {|{"returned":"Some","elapsed_seconds":%.6f,"kernel_verified":false}
%!|} (Unix.gettimeofday () -. started)
    | None -> Printf.printf {|{"returned":"None","elapsed_seconds":%.6f,"kernel_verified":false}
%!|} (Unix.gettimeofday () -. started); exit 2
  with error ->
    Printf.eprintf "%s\\n%s\\n%!" (Printexc.to_string error) (Printexc.get_backtrace ()); exit 3
''')
    executable = build / "nutcore-run"
    if args.split_model:
        split = build / "split"
        split.mkdir(exist_ok=True)
        stmts = list(re.finditer(r"(?m)^\(\*\* val lo_module_0_stmt_(\d+)\s*:", generated))
        chunks = list(re.finditer(r"(?m)^\(\*\* val lo_module_0_stmts_chunk_(\d+)\s*:", generated))
        tail = re.search(r"(?m)^\(\*\* val lo_module_0_stmts\s*:", generated)
        if not stmts or not chunks or not tail:
            raise SystemExit("Split rejected: unexpected extraction declaration layout")
        (split / "Common.ml").write_text(generated[:stmts[0].start()])
        statement_bodies = {}
        for i, match in enumerate(stmts):
            stop = stmts[i + 1].start() if i + 1 < len(stmts) else chunks[0].start()
            body = generated[match.start():stop]
            number = int(match[1])
            if set(map(int, re.findall(r"\blo_module_0_stmt_(\d+)\b", body))) - {number}:
                raise SystemExit("Split rejected: statement has a peer-definition dependency")
            statement_bodies[number] = body
        module_paths = []
        partition = []
        for i, match in enumerate(chunks):
            stop = chunks[i + 1].start() if i + 1 < len(chunks) else tail.start()
            body = generated[match.start():stop]
            members = list(map(int, re.findall(r"\blo_module_0_stmt_(\d+)\b", body)))
            if len(members) > 128 or len(members) != len(set(members)):
                raise SystemExit("Split rejected: chunk does not have unique <=128 statement references")
            name = "Chunk" + str(int(match[1])).zfill(3)
            path = split / (name + ".ml")
            path.write_text("open Common\n\n" + "".join(statement_bodies[n] for n in members) + body)
            module_paths.append(path)
            partition.append({"module": name, "statement_ids": members, "sha256": sha(path)})
        all_members = [n for chunk in partition for n in chunk["statement_ids"]]
        if len(all_members) != len(statement_bodies) or set(all_members) != set(statement_bodies):
            raise SystemExit("Split rejected: incomplete or duplicated statement coverage")
        qualified_tail = re.sub(r"\blo_module_0_stmts_chunk_(\d+)\b",
            lambda m: "Chunk" + m[1].zfill(3) + "." + m[0], generated[tail.start():])
        model = split / "NutCoreRun.ml"
        model.write_text("open Common\n\n" + qualified_tail)
        split_driver = split / "main.ml"
        split_driver.write_text(driver.read_text())
        manifest = {
            "original_extraction_sha256": sha(build / "NutCoreRun.ml"),
            "common_sha256": sha(split / "Common.ml"), "model_tail_sha256": sha(model),
            "transformation": "Original common prefix, statement and chunk declaration text retained byte-for-byte; only chunk references in the final tail are module-qualified. No arithmetic, runner, model AST, inputs or choices are rewritten.",
            "partition": partition, "is_kernel_execution_evidence": False,
        }
        (split / "partition.json").write_text(json.dumps(manifest, indent=2) + "\n")
        commands = [["ocamlfind", "ocamlopt", "-w", "-a", "-package", "zarith,unix", "-I", split, "-c", path]
            for path in [split / "Common.ml", *module_paths, model]]
        commands.append(["ocamlfind", "ocamlopt", "-w", "-a", "-package", "zarith,unix", "-linkpkg", "-I", split,
            "-o", executable, split / "Common.cmx", *[p.with_suffix(".cmx") for p in module_paths], model.with_suffix(".cmx"), split_driver])
        builder = split / "build.sh"
        builder.write_text("#!/bin/sh\nset -e\n" + "\n".join(shlex.join(list(map(str, command))) for command in commands) + "\n")
        build_stage = invoke("ocaml-split-build", ["/bin/sh", builder])
    else:
        build_stage = invoke("ocaml-build", ["ocamlfind", "ocamlopt", "-w", "-a", "-package", "zarith,unix", "-linkpkg",
            "-I", build, "-o", executable, build / "NutCoreRun.mli", build / "NutCoreRun.ml", driver])
    if build_stage["status"] != "passed":
        report["status"] = "native_build_failed"
        save()
        return 1
    report["native_executable_sha256"] = sha(executable)
    if args.build_only:
        report["status"] = "built_without_execution"
    else:
        stage = invoke("actual-run", [executable], timeout=args.timeout, limited=True)
        report["status"] = "diagnostic_" + stage["status"]
        report["run_stdout"] = (build / "actual-run.log").read_text()
        report["note"] = "Some is an extracted diagnostic candidate only; timeout/None/exception is never a proof of an assertion. No retry was started."
    save()
    print("report: " + str(report_path), flush=True)
    return 0 if report["status"] in ("built_without_execution", "diagnostic_passed") else 1


if __name__ == "__main__":
    raise SystemExit(main())
