#!/usr/bin/env python3
"""Copy and SHA-check completed modules without altering a still-running build."""
import argparse
import hashlib
import json
import shutil
import time
from pathlib import Path


_SHA_CACHE = {}
_SHA_CACHE_HITS = 0
_SHA_FILE_READS = 0
_SHA_QUIET_NS = 2_000_000_000


def sha(p):
    """Reuse a digest only while the file identity and metadata are unchanged."""
    global _SHA_CACHE_HITS, _SHA_FILE_READS
    p = Path(p)

    def identity():
        st = p.stat()
        return (str(p.resolve()), st.st_dev, st.st_ino, st.st_size,
                st.st_mtime_ns, st.st_ctime_ns)

    before = identity()
    # Recently written files may share one coarse filesystem timestamp tick.
    # Rehash them until quiet instead of trusting unchanged metadata alone.
    if before in _SHA_CACHE and time.time_ns() - before[-1] >= _SHA_QUIET_NS:
        _SHA_CACHE_HITS += 1
        return _SHA_CACHE[before]
    _SHA_FILE_READS += 1
    digest = hashlib.sha256()
    with p.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    if identity() != before:
        raise RuntimeError('Artifact changed while hashing: ' + str(p))
    value = digest.hexdigest()
    _SHA_CACHE[before] = value
    return value


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--transformation-report', type=Path, required=True)
    ap.add_argument('--build-report', type=Path, required=True)
    ap.add_argument('--output-root', type=Path, required=True)
    ap.add_argument('--native-root', type=Path, required=True)
    ap.add_argument('--output-transformation-report', type=Path, required=True)
    ap.add_argument('--output-build-report', type=Path, required=True)
    ap.add_argument('--exclude-source', action='append', default=[],
                    help='Omit this proof source and its completed dependents for rebuilding.')
    a = ap.parse_args()
    t = json.loads(a.transformation_report.read_text())
    observed = json.loads(a.build_report.read_text())
    base = json.loads(Path(t['base_build_report']).read_text())
    if base['status'] != 'compile_passed':
        raise RuntimeError('Unvalidated parent base')
    modules = {**base['modules'], **observed['modules']}
    passed = {rel: row for rel, row in modules.items() if row['status'] in
              ['passed', 'reused_current_isolated_artifact', 'verified_baseline_data_prefix_reuse']}
    excluded = set(a.exclude_source)
    known_sources = {row['source'] for row in t['files']}
    if not excluded <= known_sources:
        raise RuntimeError('Unknown excluded source: ' + ', '.join(sorted(excluded - known_sources)))
    removed = set(passed) & excluded
    while True:
        dependents = {rel for rel, row in passed.items()
                      if set(row.get('local_dependencies', {})) & removed}
        updated = removed | dependents
        if updated == removed:
            break
        removed = updated
    passed = {rel: row for rel, row in passed.items() if rel not in removed}
    for rel, row in passed.items():
        if not set(row.get('local_dependencies', {})) <= passed.keys():
            raise RuntimeError('Completed module has an incomplete dependency: ' + rel)
    old = Path(t['output_root'])
    native_before = Path(t['baseline_root'])
    source = Path(t['source_root'])
    out, native = a.output_root.resolve(), a.native_root.resolve()
    if out.exists() or native.exists():
        raise RuntimeError('Choose fresh immutable snapshot roots')
    rows = {r['source']: r for r in t['files']}
    selected = []
    for rel, result in passed.items():
        row = rows[rel]
        if (sha(old/'proof'/rel) != row['after_sha256'] or
            row['after_sha256'] != result['source_sha256'] or
            sha((old/'proof'/rel).with_suffix('.vo')) != result['vo_sha256']):
            raise RuntimeError('Source or compiled artifact changed: ' + rel)
        for dep, expected in result.get('local_dependencies', {}).items():
            if sha((old/'proof'/dep).with_suffix('.vo')) != expected:
                raise RuntimeError('Dependency changed: ' + dep)
        candidates = [native_before/'proof'/rel, source/'proof'/rel]
        if t.get('original_source_snapshot_root'):
            candidates.insert(0, Path(t['original_source_snapshot_root'])/rel)
        original = next((p for p in candidates
                         if p.is_file() and sha(p) == row['before_sha256']), None)
        if original is None:
            raise RuntimeError('Original source unavailable: ' + rel)
        selected.append((rel, row, result, original))
    library = (native_before/'firrtl2coq').resolve()
    for artifact in t['baseline_artifacts']:
        p, vo = Path(artifact['source']), Path(artifact['vo'])
        if not p.is_absolute():
            p = native_before/p
        if not vo.is_absolute():
            vo = native_before/vo
        if p.is_relative_to(native_before/'proof'):
            continue
        if sha(p) != artifact['source_sha256'] or sha(vo) != artifact['vo_sha256']:
            raise RuntimeError('Generic ABI artifact changed: ' + str(p))
    for root in [out, native]:
        (root/'proof').mkdir(parents=True)
        (root/'firrtl2coq').symlink_to(library, target_is_directory=True)
    for rel, row, result, original in selected:
        dst, before = out/'proof'/rel, native/'proof'/rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        before.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(old/'proof'/rel, dst)
        shutil.copyfile((old/'proof'/rel).with_suffix('.vo'), dst.with_suffix('.vo'))
        shutil.copyfile(original, before)
        if (sha(dst) != row['after_sha256'] or
            sha(dst.with_suffix('.vo')) != result['vo_sha256'] or
            sha(before) != row['before_sha256']):
            raise RuntimeError('Copied snapshot hash mismatch: ' + rel)
    for rel, _, result, _ in selected:
        for dep, expected in result.get('local_dependencies', {}).items():
            if sha((out/'proof'/dep).with_suffix('.vo')) != expected:
                raise RuntimeError('Copied dependency mismatch: ' + dep)
    frozen = {**t, 'status': 'immutable_completed_subset',
              'baseline_root': str(native), 'output_root': str(out),
              'files': [row for _, row, _, _ in selected],
              'new_sources': [], 'reused_module_count': len(selected),
              'parent_build_report': str(a.build_report.resolve()),
              'parent_observed_status': observed['status'],
              'completed_original_assertion_delta': 0,
              'excluded_sources_requested': sorted(excluded),
              'excluded_completed_sources_and_dependents': sorted(removed),
              'claim': 'Only copied completed modules are validated; unfinished parent targets are not certified.'}
    complete = {'status': 'compile_passed', 'verification_root': str(out),
                'modules': passed, 'module_count': len(passed),
                'claim': 'Complete compatible catalogue of the immutable completed subset; recursive kernel validation is separate.',
                'parent_build_report': str(a.build_report.resolve()),
                'parent_observed_status': observed['status'],
                'source_vo_native_and_dependency_hashes_checked': True,
                'parent_build_not_modified': True,
                'completed_original_assertion_delta': 0}
    complete['excluded_sources_requested'] = sorted(excluded)
    complete['excluded_completed_sources_and_dependents'] = sorted(removed)
    complete['sha_cache_unique_file_reads'] = len(_SHA_CACHE)
    complete['sha_file_read_operations'] = _SHA_FILE_READS
    complete['sha_cache_hits'] = _SHA_CACHE_HITS
    complete['sha_cache_quiet_nanoseconds'] = _SHA_QUIET_NS
    complete['sha_cache_checks_file_identity_mtime_and_ctime'] = True
    a.output_transformation_report.write_text(json.dumps(frozen, indent=2)+'\n')
    a.output_build_report.write_text(json.dumps(complete, indent=2)+'\n')
    print(json.dumps({'status': 'immutable_completed_subset', 'modules': len(passed),
                      'parent_observed_status': observed['status']}))


if __name__ == '__main__':
    main()
