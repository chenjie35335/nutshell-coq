#!/usr/bin/env python3
"""Limit only this user's Coq processes belonging to this proof workspace.

Run in the host PID namespace to cover legacy jobs launched before the gate.
Other users and processes outside this workspace are never signalled.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import signal
import time

ROOT = Path(__file__).resolve().parents[2]


def jobs():
    found = []
    for path in Path('/proc').iterdir():
        if not path.name.isdecimal():
            continue
        try:
            if path.stat().st_uid != os.getuid():
                continue
            comm = (path/'comm').read_text().strip()
            if comm not in ('coqc', 'coqchk'):
                continue
            exe = (path/'exe').resolve()
            if not str(exe).startswith('/home/chensj/'):
                continue
            args = (path/'cmdline').read_bytes().replace(b'\0', b' ').decode()
            cwd = (path/'cwd').resolve()
            if str(ROOT) not in args and not cwd.is_relative_to(ROOT):
                continue
            status = dict(line.split(':', 1) for line in (path/'status').read_text().splitlines() if ':' in line)
            found.append({'pid': int(path.name), 'comm': comm, 'args': args,
                          'rss_bytes': int(status.get('VmRSS', '0').split()[0])*1024,
                          'start_ticks': (path/'stat').read_text().split()[21]})
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    parser.add_argument('--once', action='store_true')
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    actions = []
    while True:
        rows = jobs()
        for row in rows:
            if args.apply:
                try:
                    limit = 32*1024**3
                    old = resource.prlimit(row['pid'], resource.RLIMIT_AS)
                    cap = limit if old[1] == resource.RLIM_INFINITY else min(limit, old[1])
                    if old != (cap, cap):
                        resource.prlimit(row['pid'], resource.RLIMIT_AS, (cap, cap))
                        actions.append({'pid': row['pid'], 'action': 'address_space_limit', 'bytes': cap})
                except ProcessLookupError:
                    continue
        mem = {s.split(':')[0]: int(s.split()[1])*1024 for s in Path('/proc/meminfo').read_text().splitlines()}
        used = mem['MemTotal']-mem['MemAvailable']
        if args.apply and used >= int(mem['MemTotal']*.725) and rows:
            victim = max(rows, key=lambda row: row['rss_bytes'])
            try:
                # Revalidate identity immediately before signalling.
                if (Path('/proc')/str(victim['pid'])/'stat').read_text().split()[21] == victim['start_ticks']:
                    os.kill(victim['pid'], signal.SIGKILL)
                    actions.append({'pid': victim['pid'], 'action': 'host_memory_pressure_stop', 'used_bytes': used})
            except ProcessLookupError:
                pass
        args.report.write_text(json.dumps({'status': 'active' if args.apply else 'inspect_only',
            'time': time.time(), 'used_bytes': used, 'total_bytes': mem['MemTotal'],
            'termination_fraction': .725, 'processes': rows, 'actions': actions[-200:]}, indent=2)+'\n')
        if args.once:
            return
        time.sleep(.5)


if __name__ == '__main__':
    main()
