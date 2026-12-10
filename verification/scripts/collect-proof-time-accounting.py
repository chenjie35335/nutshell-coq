#!/usr/bin/env python3
"""Recompute snapshot accounting; parallel job wall sums are never elapsed time."""
import argparse
import datetime
import hashlib
import json
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
V = ROOT/'verification'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--token-report', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    tokens = json.loads(args.token_report.read_text())
    kernel_rows = []
    kernel_logs = set()
    seen_kernel = set()
    def add_kernel_report(path):
        try:
            report = json.loads(path.read_text())
        except (ValueError, OSError):
            return
        command = report.get('command', [])
        if not command or Path(command[0]).name != 'coqchk' or not isinstance(report.get('wall_seconds'), (int, float)):
            return
        key = (tuple(command), report.get('log'), report.get('wall_seconds'), report.get('exit_code'), report.get('status'))
        if key in seen_kernel:
            return
        seen_kernel.add(key)
        log = report.get('log')
        if log:
            kernel_logs.add(str(Path(log).resolve().parent))
        kernel_rows.append({'report': str(path.relative_to(ROOT)), 'status': report.get('status'),
                            'exit_code': report.get('exit_code'), 'wall_seconds': report['wall_seconds'],
                            'targets': report.get('targets'), 'log': log,
                            'recursive': report.get('recursive'), 'admit': report.get('admit'), 'norec': report.get('norec')})
    for path in sorted((V/'reports').glob('*kernel-validation.json')):
        add_kernel_report(path)
    # Scan execution metrics, not copied build-report module tables (which repeat reused jobs).
    # Canonical JSON-content hashes deduplicate copied metric records and symlink aliases.
    rows = {}
    errors = []
    for folder, directories, files in os.walk(V/'build'):
        directories[:] = [name for name in directories if name not in ('proof', 'firrtl2coq', '.git', '.coq-native', '_build')]
        for name in files:
            if name.endswith('kernel-validation.json'):
                add_kernel_report(Path(folder)/name)
            if not (name.endswith('.memory.json') or name in ('memory.json', 'kernel-memory.json')):
                continue
            path = Path(folder)/name
            try:
                metric = json.loads(path.read_text())
                wall = metric.get('wall_seconds')
                if not isinstance(wall, (int, float)):
                    continue
                key = hashlib.sha256(json.dumps(metric, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                label = str(path.relative_to(ROOT))
                if key in rows:
                    rows[key]['metric_copies'].append(label)
                    continue
                kind = 'kernel_path_metrics' if 'kernel' in str(path).lower() or str(path.parent.resolve()) in kernel_logs else 'other_proof_job_metrics'
                rows[key] = {'metric_sha256': key, 'metric_copies': [label], 'classification': kind,
                             'wall_seconds': wall, 'exit_code': metric.get('exit_code'),
                             'stopped_for_host_memory_pressure': metric.get('stopped_for_host_memory_pressure'),
                             'peak_rss_bytes': metric.get('peak_rss_bytes')}
            except (ValueError, OSError) as error:
                errors.append({'path': str(path.relative_to(ROOT)), 'error': type(error).__name__})
    jobs = list(rows.values())
    def file_row(path, role):
        data = path.read_bytes()
        return {'path': str(path.relative_to(ROOT)), 'physical_lines': len(data.splitlines()),
                'sha256': hashlib.sha256(data).hexdigest(), 'role': role}
    generated = [file_row(V/'NutCore.v', 'Primary selected generated flattened model, original assumptions/assertions and8 proof invocations.'),
                 file_row(V/'proof/NutCoreModel.v', 'Exact generated definition prefix reused by proofs; overlaps NutCore.v and must not be added as independent generated design size.'),
                 file_row(V/'reexport/NutCore.v', 'Separate reexport artifact; not the selected primary model and not added to primary LOC.')]
    stage = json.loads((V/'reports/stage-conditional-endpoints.json').read_text())
    accepted = stage['assertions_with_certified_unconditional_or_recorded_conditional_endpoints']
    conditional = stage['strict_stage_accepted_conditional_count']
    final_evidence = None
    if accepted == 81:
        kernel_path = V/'reports/final-pc-gpr-memory-kernel-validation.json'
        audit_path = V/'reports/final-pc-gpr-memory-kernel-artifact-audit.json'
        kernel, audit = json.loads(kernel_path.read_text()), json.loads(audit_path.read_text())
        if kernel.get('status') != 'passed' or kernel.get('exit_code') != 0 or audit.get('status') != 'passed' or audit['kernel_report_sha256'] != hashlib.sha256(kernel_path.read_bytes()).hexdigest():
            raise RuntimeError('81 stage snapshot requires retained passed kernel and hash-bound artifact audit')
        final_evidence = {'kernel_report': str(kernel_path.relative_to(ROOT)),
                          'artifact_audit': str(audit_path.relative_to(ROOT)),
                          'kernel_wall_seconds': kernel['wall_seconds'],
                          'kernel_exit_code': kernel['exit_code'],
                          'changed_during_check': kernel['changed_during_check'],
                          'artifact_hash_checks': audit['hash_checks']}
    active = []
    for line in subprocess.check_output(['ps','-eo','pid,etime,rss,comm,args'],text=True).splitlines()[1:]:
        fields = line.split(None,4)
        if len(fields) != 5:
            continue
        pid,elapsed,rss,command,arguments = fields
        if command not in ('coqc','coqchk') or 'nutshell-coq/verification' not in arguments:
            continue
        active.append({'pid':int(pid),'elapsed':elapsed,'rss_kib':int(rss),
                       'command':command,'target_or_source':arguments.split()[-1]})
    now = datetime.datetime.now(datetime.timezone.utc)
    started = tokens.get('proof_time', {}).get('root_thread_created_at_unix')
    token_keys = ['usage_total', 'uncached_input_tokens', 'noncached_input_plus_output_tokens', 'usage_field_reporting',
                  'cache_write_observed_sum', 'usage_interpretation', 'thread_count', 'observed_thread_count']
    summary = {'status': 'accepted81-stage-snapshot-extra-checks-pending' if accepted == 81 else 'live-snapshot-final-endpoints-and-kernel-pending', 'snapshot_utc': now.isoformat(),
               'collector_script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'acceptance_count_unchanged': accepted, 'unconditional_original_count_unchanged': 8,
               'stage_scope': {'accepted':accepted,'unconditional':8,'conditional':conditional,'TLB_deferred':20,'whole_goal_complete':False},
               'accepted_stage_evidence': final_evidence, 'active_additional_project_checks':active,
               'additional_checks_pending':bool(active), 'snapshot_is_global_final_total':False,
               'time': {'root_thread_created_at_unix': started,
                        'root_thread_wall_elapsed_seconds': now.timestamp()-started if started is not None else None,
                        'wall_elapsed_definition': 'Calendar elapsed since root-thread creation, includes idle, waits and all work; not CPU time and not isolated compiler time.',
                        'recorded_unique_job_wall_seconds_sum': sum(r['wall_seconds'] for r in jobs),
                        'recorded_metric_job_count': len(jobs),
                        'recorded_non_kernel_path_job_wall_seconds_sum': sum(r['wall_seconds'] for r in jobs if r['classification']=='other_proof_job_metrics'),
                        'recorded_kernel_path_job_wall_seconds_sum': sum(r['wall_seconds'] for r in jobs if r['classification']=='kernel_path_metrics'),
                        'coqchk_reported_run_wall_seconds_sum': sum(r['wall_seconds'] for r in kernel_rows),
                        'coqchk_reported_run_count': len(kernel_rows),
                        'coqchk_report_deduplication': 'Command, log, wall duration, exit status and report status identify one recorded run; exact report copies deduplicated. Distinct retry durations retained.',
                        'sum_warning': 'Each sum adds per-job wall durations. Parallel overlaps are counted repeatedly; none is total elapsed proof time. Kernel-report sum overlaps kernel metric sum and must never be added to it.'},
               'token_snapshot': {'report': str(args.token_report), 'snapshot_utc': tokens['snapshot_utc'],
                                  'root_thread': tokens['root_thread'], **{k:tokens[k] for k in token_keys if k in tokens},
                                  'counter_decrease_threads': [r['thread_id'] for r in tokens['threads'] if r.get('cumulative_counter_decreases', 0)],
                                  'scope': tokens['scope'], 'limitations': tokens['limitations']},
               'generated_files': generated,
               'source_scope': {'primary_LOC': generated[0]['physical_lines'],
                                'definition': 'verification/NutCore.v physical source lines only; verification/build copies, reexport and extracted model prefix are reported separately and not double-counted.',
                                'proof_directory': tokens['proof_directory'],
                                'proof_LOC_warning': 'Includes generated bindings/model and unvalidated development; not handwritten or certified proof LOC.'},
               'metric_deduplication': 'Exact canonical JSON-content SHA across metrics; copies/symlinks counted once. Distinct completed job metric contents retained. In-flight jobs without finalized metrics excluded.',
               'metric_classification': 'Kernel report log-directory match or kernel in path; other entries labeled proof jobs, not asserted to be exclusively coqc CPU work.',
               'kernel_report_runs': kernel_rows, 'job_metric_records': jobs, 'metric_read_errors': errors,
               'limitations': ['Historical metrics may be absent; this is recorded-job coverage, not a claim of every past job.',
                               'Exact copied records are deduplicated; two independent jobs with byte-identical metrics cannot be distinguished.',
                               'Stopped/failed/retried job durations are retained, not proof success.',
                               'Accepted-stage snapshot is final for that81-item acceptance event, not a global total; extra parallel checks and future work can add time/tokens.',
                               'Token cache reads are included in input, reasoning in output; neither is added twice. Missing cache-write field remains unknown.'],
               'recompute_tokens_command': 'sh verification/scripts/with-proof-env.sh python3 verification/scripts/collect-stage-accounting.py --root-thread '+tokens['root_thread']+' --report '+str(args.token_report),
               'recompute_this_command': 'sh verification/scripts/with-proof-env.sh python3 verification/scripts/collect-proof-time-accounting.py --token-report '+str(args.token_report)+' --report '+str(args.report)}
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(summary, ensure_ascii=False, indent=2)+'\n')
    print(json.dumps({'status': summary['status'], 'time': summary['time'], 'thread_count': tokens['thread_count'], 'primary_LOC': summary['source_scope']['primary_LOC']}))


if __name__ == '__main__':
    main()
