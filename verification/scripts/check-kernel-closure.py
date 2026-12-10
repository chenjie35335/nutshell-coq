#!/usr/bin/env python3
"""Hash the coqdep closure and run full recursive coqchk; no skipped imports."""
import argparse
import hashlib
import json
import resource
import shlex
import shutil
import subprocess
import sys
import time
from pathlib import Path


def validate_reusable_manifest(path, base, roots, expected_command, targets, compiler):
    data = path.read_bytes()
    saved = json.loads(data)
    if saved.get('status') != 'manifest_only' or saved.get('kernel_started') is not False:
        raise RuntimeError('Reuse requires a completed manifest-only report')
    for key, value in (('recursive', True), ('admit', False), ('norec', False)):
        if type(saved.get(key)) is not bool or saved[key] is not value:
            raise RuntimeError('Invalid reusable manifest flag: '+key)
    if saved.get('targets') != targets or saved.get('command') != expected_command:
        raise RuntimeError('Reusable manifest targets/root mappings/command differ')
    if any(flag in saved['command'] for flag in ('-admit', '-norec')):
        raise RuntimeError('Reusable manifest disables recursive checking')
    if saved.get('verification_root', str(base)) != str(base):
        raise RuntimeError('Reusable manifest verification_root differs')
    # Older manifests omit verification_root. The exact complete command check
    # above binds every resolved local namespace root and target, so no root
    # remapping is allowed when accepting that old format.
    if saved.get('compiler') != compiler:
        raise RuntimeError('Reusable manifest compiler identity differs')
    if saved.get('closure_method') != 'recursive coqdep traversal, including Require-only imports':
        raise RuntimeError('Unexpected reusable closure method')
    artifacts = saved.get('artifacts')
    external = saved.get('coqdep_reported_external_artifacts')
    if not isinstance(artifacts, list) or not artifacts or not isinstance(external, list):
        raise RuntimeError('Reusable manifest lacks complete local/external artifact lists')
    def digest(path):
        before = path.stat()
        value = hashlib.sha256()
        with path.open('rb') as stream:
            for chunk in iter(lambda: stream.read(1024*1024), b''):
                value.update(chunk)
        after = path.stat()
        fields = ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns')
        if any(getattr(before,key) != getattr(after,key) for key in fields):
            raise RuntimeError('Artifact changed while rehashing: '+str(path))
        return value.hexdigest()
    def resolve(label):
        item = Path(label)
        return (base/item).resolve() if not item.is_absolute() else item.resolve()
    observed = set(); source_paths = set(); checked = 0
    for row in artifacts:
        source, vo = resolve(row['source']), resolve(row['vo'])
        if source.suffix != '.v' or vo != source.with_suffix('.vo'):
            raise RuntimeError('Invalid reusable source/vo pair')
        if not any(source.is_relative_to(root) for root in roots.values()):
            raise RuntimeError('Reusable source outside selected namespace roots')
        if source in source_paths:
            raise RuntimeError('Duplicate reusable source row')
        source_paths.add(source)
        for key, artifact in (('source', source), ('vo', vo)):
            if digest(artifact) != row[key+'_sha256']:
                raise RuntimeError('Reusable artifact hash changed: '+str(artifact))
            observed.add(artifact);checked += 1
    for target in targets:
        prefix, dot, rest = target.partition('.')
        if not dot or prefix not in roots or (roots[prefix]/(rest.replace('.', '/')+'.v')).resolve() not in source_paths:
            raise RuntimeError('Reusable manifest omits actual target source: '+target)
    for row in external:
        artifact = resolve(row['vo'])
        if artifact in observed or artifact.suffix not in ('.vo','.vos'):
            raise RuntimeError('Invalid duplicate/external artifact row')
        if digest(artifact) != row['vo_sha256']:
            raise RuntimeError('Reusable external artifact changed: '+str(artifact))
        observed.add(artifact);checked += 1
    if path.read_bytes() != data:
        raise RuntimeError('Reusable manifest changed during validation')
    return saved, {'path':str(path.resolve()), 'sha256':hashlib.sha256(data).hexdigest(),
                   'hash_checks_before_kernel':checked,
                   'verification_root_inferred_from_exact_command': 'verification_root' not in saved}


def run_reused_manifest(args, base, report_path, output, roots, flags, effective_stack):
    source_manifest = args.reuse_manifest.resolve()
    if source_manifest == report_path:
        raise RuntimeError('Reuse output must not overwrite the input manifest')
    command = ['coqchk','-silent','-bytecode-compiler','yes','-o',*flags,*args.targets]
    compiler = subprocess.check_output(['coqc','--version'],text=True).strip()
    saved, audit = validate_reusable_manifest(source_manifest,base,roots,command,args.targets,compiler)
    report = dict(saved)
    report.update(status='manifest_only' if args.manifest_only else 'running', claim=args.claim,
        verification_root=str(base), kernel_started=not args.manifest_only,
        reused_manifest=audit, command=command, compiler=compiler, log=str(output/'kernel.log'),
        stack_limit={'requested_kib':args.stack_limit_kib,
                     'effective_kib':None if effective_stack == resource.RLIM_INFINITY else effective_stack//1024,
                     'unlimited':effective_stack == resource.RLIM_INFINITY})
    report_path.write_text(json.dumps(report,indent=2)+'\n')
    if args.manifest_only:
        print(json.dumps({'status':'manifest_only','reused_manifest':audit,'kernel_started':False}))
        return 0
    started = time.monotonic()
    with (output/'kernel.log').open('w') as log:
        rc = subprocess.run([sys.executable,str(Path(__file__).with_name('proof-memory-budget.py')),
            '--metrics',str(output/'memory.json'),'--',*command],cwd=base,stdout=log,stderr=subprocess.STDOUT).returncode
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    def resolve(label):
        path = Path(label)
        return base/path if not path.is_absolute() else path
    changed = [row['source'] for row in report['artifacts']
               if digest(resolve(row['source'])) != row['source_sha256']
               or digest(resolve(row['vo'])) != row['vo_sha256']]
    changed += [row['vo'] for row in report['coqdep_reported_external_artifacts']
                if digest(resolve(row['vo'])) != row['vo_sha256']]
    if hashlib.sha256(source_manifest.read_bytes()).hexdigest() != audit['sha256']:
        changed.append(str(source_manifest))
    if (output/'memory.json').exists():
        report['memory_metrics'] = json.loads((output/'memory.json').read_text())
    report.update(exit_code=rc,wall_seconds=time.monotonic()-started,changed_during_check=changed,
                  status='artifacts_changed' if changed else 'passed' if rc == 0 else 'failed')
    report_path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({key:report[key] for key in ('status','exit_code','wall_seconds','changed_during_check')}))
    return rc or bool(changed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verification-root', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('--claim', default='Recursive kernel validation of the named modules only.')
    parser.add_argument('--manifest-only', action='store_true')
    parser.add_argument('--reuse-manifest', type=Path,
                        help='Rehash and reuse a completed identical-root manifest without repeating coqdep traversal.')
    parser.add_argument('--stack-limit-kib', type=int, default=262144,
                        help='Minimum process stack limit for recursive checking (default: 262144 KiB).')
    parser.add_argument('targets', nargs='+')
    args = parser.parse_args()
    if args.stack_limit_kib <= 0:
        parser.error('--stack-limit-kib must be positive')
    stack_soft, stack_hard = resource.getrlimit(resource.RLIMIT_STACK)
    requested_stack = args.stack_limit_kib * 1024
    if stack_soft != resource.RLIM_INFINITY and stack_soft < requested_stack:
        if stack_hard != resource.RLIM_INFINITY and requested_stack > stack_hard:
            parser.error('Requested stack limit exceeds the process hard limit')
        resource.setrlimit(resource.RLIMIT_STACK, (requested_stack, stack_hard))
    effective_stack = resource.getrlimit(resource.RLIMIT_STACK)[0]
    base = args.verification_root.resolve()
    report_path = args.report.resolve()
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    report_path.parent.mkdir(parents=True, exist_ok=True)
    roots = {'NutProof': base/'proof', 'firrtl': base/'firrtl2coq/src',
             'simplssrlib': base/'firrtl2coq/lib/simplssrlib', 'nbits': base/'firrtl2coq/lib/nbits'}
    roots = {name: path.resolve() for name, path in roots.items()}
    for tool in ('coqdep', 'coqchk', 'coqc'):
        path = shutil.which(tool)
        if not path or not str(Path(path).resolve()).startswith('/home/chensj/'):
            parser.error('Run through with-proof-env.sh: '+tool+' must be under /home/chensj')
    flags = []
    for name, path in roots.items():
        flags += ['-R' if name == 'firrtl' else '-Q', str(path), name]
    if args.reuse_manifest is not None:
        return run_reused_manifest(args, base, report_path, output, roots, flags, effective_stack)
    def local(path):
        return any(path.is_relative_to(root) for root in roots.values())
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    def label(path):
        return str(path.relative_to(base)) if path.is_relative_to(base) else str(path)
    pending = []
    for target in args.targets:
        prefix, dot, rest = target.partition('.')
        if not dot or prefix not in roots:
            parser.error('Unsupported target namespace: '+target)
        pending.append(roots[prefix]/(rest.replace('.', '/')+'.v'))
    seen = set()
    external = set()
    while pending:
        source = pending.pop().resolve()
        if source in seen:
            continue
        if not source.is_file():
            raise RuntimeError('Missing local source: '+str(source))
        seen.add(source)
        command = ['coqdep', *flags, str(source)]
        result = subprocess.run(command, cwd=base, text=True, capture_output=True, check=True)
        if any(word in result.stderr.lower() for word in ('not found', 'not been found', 'cannot find')):
            raise RuntimeError(result.stderr)
        for line in result.stdout.replace('\\\n', ' ').splitlines():
            _, sep, dependencies = line.partition(':')
            if not sep:
                continue
            for name in shlex.split(dependencies):
                artifact = Path(name)
                if artifact.suffix not in ('.vo', '.vos'):
                    continue
                artifact = (base/artifact).resolve() if not artifact.is_absolute() else artifact.resolve()
                if local(artifact):
                    pending.append(artifact.with_suffix('.v'))
                elif artifact.exists():
                    external.add(artifact)
    artifacts = []
    for source in sorted(seen):
        vo = source.with_suffix('.vo')
        if not vo.is_file():
            raise RuntimeError('Missing compiled artifact: '+str(vo))
        artifacts.append({'source': label(source), 'source_sha256': digest(source),
                          'vo': label(vo), 'vo_sha256': digest(vo)})
    external_rows = [{'vo': str(path), 'vo_sha256': digest(path)} for path in sorted(external)]
    command = ['coqchk', '-silent', '-bytecode-compiler', 'yes', '-o', *flags, *args.targets]
    report = {'status': 'manifest_only' if args.manifest_only else 'running',
              'claim': args.claim, 'targets': args.targets, 'command': command,
              'recursive': True, 'kernel_started': not args.manifest_only, 'admit': False, 'norec': False,
              'verification_root': str(base),
              'closure_method': 'recursive coqdep traversal, including Require-only imports',
              'artifacts': artifacts, 'coqdep_reported_external_artifacts': external_rows,
              'coverage_note': 'Hashes cover local source/vo closure and reported external artifacts; recursive coqchk also checks all other external imports.',
              'compiler': subprocess.check_output(['coqc', '--version'], text=True).strip(),
              'stack_limit': {'requested_kib': args.stack_limit_kib,
                              'effective_kib': None if effective_stack == resource.RLIM_INFINITY else effective_stack // 1024,
                              'unlimited': effective_stack == resource.RLIM_INFINITY},
              'log': str(output/'kernel.log')}
    def save():
        report_path.write_text(json.dumps(report, indent=2)+'\n')
    save()
    if args.manifest_only:
        print(json.dumps({'status': report['status'], 'local_dependencies': len(artifacts)}))
        return 0
    start = time.monotonic()
    with (output/'kernel.log').open('w') as log:
        rc = subprocess.run([sys.executable, str(Path(__file__).with_name('proof-memory-budget.py')), '--metrics', str(output/'memory.json'), '--', *command], cwd=base, stdout=log, stderr=subprocess.STDOUT).returncode
    changed = [row['source'] for row in artifacts
               if digest(base/row['source']) != row['source_sha256']
               or digest(base/row['vo']) != row['vo_sha256']]
    changed += [row['vo'] for row in external_rows if digest(Path(row['vo'])) != row['vo_sha256']]
    if (output/'memory.json').exists():
        report['memory_metrics'] = json.loads((output/'memory.json').read_text())
    report.update(exit_code=rc, wall_seconds=time.monotonic()-start, changed_during_check=changed,
                  status='artifacts_changed' if changed else 'passed' if rc == 0 else 'failed')
    save()
    print(json.dumps({k: report[k] for k in ('status', 'exit_code', 'wall_seconds', 'changed_during_check')}))
    return rc or bool(changed)


if __name__ == '__main__':
    raise SystemExit(main())
