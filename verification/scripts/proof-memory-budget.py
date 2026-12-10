#!/usr/bin/env python3
"""Shared admission control for Coq jobs; all managed launchers use this gate.

Uses host MemAvailable (including reclaimable cache), a 75% ceiling, 2.5% host
headroom, and conservative reservations. External allocations cannot be capped
by this userspace scheduler. Peak RSS history persists across invocations.
"""
import argparse
import fcntl
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time
import uuid

GIB = 1024**3
PROCESS_CAP = 32*GIB
ADMISSION_FRACTION = 0.725
CEILING_FRACTION = 0.75
PRESSURE_STOP_FRACTION = 0.725
STATE = Path(__file__).resolve().parents[1] / 'reports' / 'proof-memory-budget-state.json'


def memory():
    fields = {line.split(':')[0]: int(line.split()[1])*1024
              for line in Path('/proc/meminfo').read_text().splitlines()}
    return fields['MemTotal'], fields['MemTotal']-fields['MemAvailable']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--estimate-gib', type=float, default=32)
    parser.add_argument('--snapshot', action='store_true')
    parser.add_argument('--metrics', type=Path)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.estimate_gib <= 0:
        parser.error('estimate must be positive')
    STATE.parent.mkdir(parents=True, exist_ok=True)
    command = args.command
    if command[:1] == ['--']:
        command = command[1:]
    lock_path = STATE.with_suffix('.lock')
    job_id = uuid.uuid4().hex
    namespace = os.readlink('/proc/self/ns/pid')
    admitted = False
    while not admitted:
        with lock_path.open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            state = json.loads(STATE.read_text()) if STATE.exists() else {'jobs': {}, 'peak_rss_bytes': 0}
            live = {}
            for key, row in state['jobs'].items():
                # Separate tool invocations can have distinct PID namespaces.
                # Never discard an unseen foreign job or key reservations by PID.
                if row.get('pid_namespace') != namespace:
                    live[key] = row
                    continue
                try:
                    os.kill(row['pid'], 0)
                except ProcessLookupError:
                    continue
                except PermissionError:
                    pass  # conservatively retain reservations we cannot inspect
                live[key] = row
            state['jobs'] = live
            total, used = memory()
            # An OOM observation must not silently raise the agreed hard cap.
            # Oversized proofs are split instead of receiving more memory.
            estimate = min(PROCESS_CAP, max(int(args.estimate_gib*GIB), int(state['peak_rss_bytes']*1.5)))
            reserved = sum(row['reservation_bytes'] for row in live.values())
            # Double counting existing managed RSS deliberately favors safety.
            slots = max(0, int((total*ADMISSION_FRACTION-used-reserved)//estimate))
            snapshot = {'total_bytes': total, 'used_bytes': used, 'ceiling_bytes': int(total*CEILING_FRACTION),
                        'headroom_bytes': int(total*(CEILING_FRACTION-ADMISSION_FRACTION)),
                        'admission_fraction': ADMISSION_FRACTION, 'pressure_stop_fraction': PRESSURE_STOP_FRACTION, 'reservation_per_job_bytes': estimate,
                        'managed_jobs': len(live), 'additional_slots': slots,
                        'estimated_total_capacity': min(os.cpu_count() or 1, len(live)+slots),
                        'time': time.time()}
            state['snapshot'] = snapshot
            if not args.snapshot and slots and len(live) < (os.cpu_count() or 1):
                state['jobs'][job_id] = {'reservation_bytes': estimate, 'command': command,
                                        'pid': os.getpid(), 'pid_namespace': namespace}
                admitted = True
            STATE.write_text(json.dumps(state, indent=2)+'\n')
        if args.snapshot:
            print(json.dumps(snapshot, indent=2))
            return 0
        if not command:
            parser.error('command required')
        if not admitted:
            time.sleep(2)
    pressure_stop = False
    try:
        started = time.monotonic()
        def limits():
            soft, hard = resource.getrlimit(resource.RLIMIT_AS)
            cap = estimate if hard == resource.RLIM_INFINITY else min(estimate, hard)
            resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
        proc = subprocess.Popen(command, start_new_session=True, preexec_fn=limits)
        while proc.poll() is None:
            try:
                status = Path(f'/proc/{proc.pid}/status').read_text()
                rss = next(int(line.split()[1])*1024 for line in status.splitlines()
                           if line.startswith('VmHWM:'))
            except (FileNotFoundError, StopIteration):
                rss = 0
            total, used = memory()
            if used >= int(total*PRESSURE_STOP_FRACTION):
                # STOP would retain RSS. Terminate this owned process group to
                # actually release memory before reaching the host 75% ceiling.
                pressure_stop = True
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
                except ProcessLookupError:
                    proc.wait()
                break
            with lock_path.open('a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                state = json.loads(STATE.read_text())
                state['peak_rss_bytes'] = max(state['peak_rss_bytes'], rss)
                state['jobs'][job_id]['reservation_bytes'] = max(estimate, int(rss*1.5))
                STATE.write_text(json.dumps(state, indent=2)+'\n')
            time.sleep(.2)
        rc = 75 if pressure_stop else proc.returncode
    finally:
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*1024
        if args.metrics:
            args.metrics.parent.mkdir(parents=True, exist_ok=True)
            args.metrics.write_text(json.dumps({'peak_rss_bytes': peak,
                'wall_seconds': time.monotonic()-started,
                'exit_code': rc if 'rc' in locals() else None,
                'stopped_for_host_memory_pressure': pressure_stop,
                'address_space_hard_limit_bytes': estimate,
                'initial_reservation_bytes': estimate}, indent=2)+'\n')
        with lock_path.open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            state = json.loads(STATE.read_text())
            state['jobs'].pop(job_id, None)
            state['peak_rss_bytes'] = max(state['peak_rss_bytes'], peak)
            state['last_completed_peak_rss_bytes'] = peak
            STATE.write_text(json.dumps(state, indent=2)+'\n')
    return rc if rc >= 0 else 128-rc


if __name__ == '__main__':
    raise SystemExit(main())
