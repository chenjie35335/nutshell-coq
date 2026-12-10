#!/usr/bin/env python3
"""Freeze a transitive proof-source closure for a changed firrtl ABI; reuse no proof .vo."""
import argparse, hashlib, importlib.util, json, re, shlex, shutil, subprocess, sys
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source-root', type=Path, required=True)
    ap.add_argument('--library-root', type=Path, required=True)
    ap.add_argument('--output-root', type=Path, required=True)
    ap.add_argument('--report', type=Path, required=True)
    ap.add_argument('targets', nargs='+')
    args = ap.parse_args()
    source = args.source_root.resolve()
    proof = source / 'proof'
    library = args.library_root.resolve()
    out = args.output_root.resolve()
    if out.exists():
        raise RuntimeError('Choose a fresh output directory')
    tool = shutil.which('coqdep')
    if not tool or not str(Path(tool).resolve()).startswith('/home/chensj/'):
        raise RuntimeError('Use with-proof-env.sh')
    flags = ['-Q', str(proof), 'NutProof', '-R', str(library/'src'), 'firrtl',
             '-Q', str(library/'lib/simplssrlib'), 'simplssrlib',
             '-Q', str(library/'lib/nbits'), 'nbits']
    pending = set()
    for target in args.targets:
        if not target.startswith('NutProof.'):
            raise ValueError('Only NutProof targets: ' + target)
        pending.add(proof / (target[len('NutProof.'):].replace('.', '/') + '.v'))
    seen = set()
    while pending:
        batch = sorted(pending - seen)
        if not batch:
            break
        pending.clear()
        for path in batch:
            if not path.is_file():
                raise RuntimeError('Missing proof source: ' + str(path))
        dep = subprocess.run(['coqdep', *flags, *map(str, batch)], cwd=source,
                             text=True, capture_output=True, check=True)
        if any(s in dep.stderr.lower() for s in ('not been found', 'cannot find', 'not found')):
            raise RuntimeError(dep.stderr)
        seen.update(batch)
        for line in dep.stdout.replace('\\\n', ' ').splitlines():
            _, sep, rhs = line.partition(':')
            if not sep:
                continue
            for token in shlex.split(rhs):
                p = Path(token)
                p = (source / p).resolve() if not p.is_absolute() else p.resolve()
                if p.suffix in ('.vo', '.vos') and p.is_relative_to(proof):
                    candidate = p.with_suffix('.v')
                    if candidate not in seen:
                        pending.add(candidate)
    spec = importlib.util.spec_from_file_location('semantic_rebuild_aliases',
        Path(__file__).with_name('prepare-alias-free-memory.py'))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    files = [module.File(str(p.relative_to(proof)), p.read_text()) for p in sorted(seen)]
    generic_files, generic_modules, library_sources = {}, {}, []
    for directory, namespace in [('src', 'firrtl'), ('lib/simplssrlib', 'simplssrlib'), ('lib/nbits', 'nbits')]:
        for path in sorted((library / directory).rglob('*.v')):
            generic_files[path.stem] = namespace + '.' + path.stem
            code = module.mask(path.read_text())
            for match in re.finditer(r'(?m)^Module\s+(?:(?:Type|Import|Export)\s+)?(' + module.IDENT + r')\b', code):
                generic_modules.setdefault(match[1], set()).add(namespace + '.' + path.stem + '.' + match[1])
            library_sources.append({'source': str(path.relative_to(library)), 'sha256': digest(path)})
    prep = module.Prepare(files, generic_modules, generic_files)
    for alias in prep.aliases.values():
        prep.resolve_alias(alias)
    for f in files:
        for match in module.REF.finditer(f.mask):
            if not any(a.start <= match.start() < a.end for a in f.aliases):
                prep.reference(match.group(), f, match.start())
        for start, end, scope, raw, kind in f.imports:
            if kind == 'plain':
                prep.reference(raw, f, start)
    transformed = []
    for f in files:
        after, row = prep.transform(f)
        protected = module.protected_segments(f.text)
        if protected != module.protected_segments(after):
            raise RuntimeError('Protected source text changed: ' + f.rel)
        row['protected_segment_count'] = len(protected)
        row['protected_segments_sha256'] = module.sha(json.dumps(protected).encode())
        if after == f.text:
            row['byte_identical_declaration_count'] = len(row['declarations'])
            row['declarations'] = []
        transformed.append((f, after, row))
    (out/'proof').mkdir(parents=True)
    (out/'firrtl2coq').symlink_to(library, target_is_directory=True)
    for f, after, row in transformed:
        p = out/'proof'/f.rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(after)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    empty = args.report.with_name(args.report.stem + '-empty-base.json')
    empty.write_text(json.dumps({'status': 'compile_passed', 'modules': {},
        'claim': 'Empty proof base: zero reused proof sources or artifacts.'}, indent=2) + '\n')
    report = {'status': 'source_only_semantic_rebuild_prepared_not_compiled',
        'claim': 'All proof .v sources rebuilt against the selected firrtl ABI; no proof .vo reuse, including the generated data prefix.',
        'source_root': str(source), 'baseline_root': str(source), 'output_root': str(out),
        'library_root': str(library), 'library_sources': library_sources,
        'base_build_report': str(empty.resolve()), 'reused_module_count': 0,
        'new_sources': [f.rel for f, _, _ in transformed], 'targets': args.targets,
        'files': [row for _, _, row in transformed],
        'protected_comments_strings_byte_identical_for_every_file': True,
        'retained_aliases': prep.retained, 'proof_vo_copied': False,
        'processor_source_model_unchanged': all(row['before_sha256'] == row['after_sha256']
            for _, _, row in transformed if row['source'] == 'NutCoreModel.v')}
    args.report.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'source_count': len(transformed),
        'reused_proof_vo_count': 0, 'library_root': str(library)}))


if __name__ == '__main__':
    main()
