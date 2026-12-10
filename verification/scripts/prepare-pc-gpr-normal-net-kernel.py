#!/usr/bin/env python3
"""Review the actual generated PC/GPR endpoint closure; kernel execution is opt-in."""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT/'verification/scripts'
TARGET = 'NutProof.OriginalPCAndGPRNormalNetConditional'
MEMORY_TARGET = 'NutProof.IMMemoryNormalNetRunEndpoints'
REQUIRED = {
    'proof/OriginalPCAndGPRNormalNetConditional.v',
    'proof/IMPCNormalNetJointInfrastructure.v',
    'proof/IMPCNormalNetJointExecution.v',
    'proof/IMPCNormalRetirementFrontier.v',
    'proof/IMPCNormalSuccessorFrontier.v',
    'proof/IMPCObservedNormalNetSuccessorBoundary.v',
    'proof/OriginalGPRHeadInfrastructureAssembly.v',
    'proof/OriginalPC45HeadInfrastructureAssembly.v',
    'proof/NutCoreModel.v',
}


def verify_reviewed_bindings(base, expected_hashes, transformation_report=None, canonical_proof=None):
    canonical_proof = canonical_proof or ROOT/'verification/proof'
    transformed = None
    report_hash = None
    if transformation_report is not None:
        data = transformation_report.read_bytes()
        report_hash = hashlib.sha256(data).hexdigest()
        transformed = {}
        for row in json.loads(data).get('files', []):
            name = Path(row['source']).stem
            if name in transformed:
                raise RuntimeError('Duplicate transformation row: '+name)
            transformed[name] = row
    bindings = []
    for name, reviewed_sha in expected_hashes.items():
        canonical = canonical_proof/(name+'.v')
        actual = base/'proof'/(name+'.v')
        canonical_sha = hashlib.sha256(canonical.read_bytes()).hexdigest()
        actual_sha = hashlib.sha256(actual.read_bytes()).hexdigest()
        if canonical_sha != reviewed_sha:
            raise RuntimeError('Canonical source differs from reviewed SHA; refresh static review: '+name)
        if transformed is None:
            if actual_sha != reviewed_sha:
                raise RuntimeError('Expanded source needs --transformation-report: '+name)
            before_sha = after_sha = reviewed_sha
        else:
            row = transformed.get(name)
            if row is None:
                raise RuntimeError('Missing reviewed module in transformation report: '+name)
            before_sha, after_sha = row['before_sha256'], row['after_sha256']
            if before_sha != reviewed_sha:
                raise RuntimeError('Transformation before_sha256 differs from reviewed canonical: '+name)
            if actual_sha != after_sha:
                raise RuntimeError('Unified source differs from transformation after_sha256: '+name)
        bindings.append({'module': name, 'canonical_source': str(canonical),
                         'canonical_reviewed_sha256': reviewed_sha, 'unified_source': str(actual),
                         'unified_source_sha256': actual_sha, 'before_sha256': before_sha,
                         'after_sha256': after_sha})
    return {'status': 'passed', 'transformation_report': str(transformation_report) if transformation_report else None,
            'transformation_report_sha256': report_hash, 'bindings': bindings}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verification-root', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('--run-kernel', action='store_true')
    parser.add_argument('--reuse-manifest', type=Path,
                        help='Use an already completed closure manifest; rehash every artifact before kernel, with no new coqdep walk.')
    parser.add_argument('--transformation-report', type=Path,
                        help='Bind reviewed canonical before_sha256 to unified expanded after_sha256.')
    parser.add_argument('--include-memory', action='store_true',
                        help='Check the generated 79/80/82 normal-net endpoint in the same recursive invocation.')
    args = parser.parse_args()
    targets = [TARGET] + ([MEMORY_TARGET] if args.include_memory else [])
    required = set(REQUIRED)
    base = args.verification_root.resolve()
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    # Audit the repository's generated NutCore: conditional endpoints do not authorize
    # replacing its open unconditional assertions. Also audit a supplied generated copy.
    sources = [(ROOT/'verification', 'repository')]
    if (base/'NutCore.v').is_file():
        sources.append((base, 'unified-root'))
    for source_root, label in sources:
        subprocess.run([sys.executable, str(SCRIPTS/'check-generated-proof-lines-exact.py'),
                        '--verification-root', str(source_root), '--baseline',
                        str(ROOT/'verification/baseline/NutCore.v.gz'), '--report',
                        str(out/(label+'-generated-diff.json'))], check=True)
    endpoint = ROOT/'verification/proof/OriginalPCAndGPRNormalNetConditional.v'
    text = endpoint.read_text()
    for token in ('Theorem generated_original_assertions', 'generated_lo_run choices inputs=Some result',
                  'lo_assumptions_along choices inputs', 'supported_run choices inputs',
                  'lo_assert_backend_wbu_checker_assert_52_45', 'B.original_assert',
                  'IMPCObservedNormalNetSuccessorBoundary'):
        if token not in text:
            raise RuntimeError('Unexpected generated endpoint statement/source: '+token)
    if args.include_memory:
        memory_text = (ROOT/'verification/proof/IMMemoryNormalNetRunEndpoints.v').read_text()
        for token in ('Theorem generated_assertions', 'generated_lo_run choices inputs=Some result',
                      'supported_run choices inputs', 'G.observation_conditions choices inputs',
                      'lo_assert_backend_wbu_checker_assert_18_79',
                      'lo_assert_backend_wbu_checker_assert_17_80',
                      'lo_assert_backend_wbu_checker_assert_15_82',
                      'IMPCObservedNormalNetSuccessorBoundary'):
            if token not in memory_text:
                raise RuntimeError('Unexpected generated memory endpoint statement/source: '+token)
        required.update('proof/'+name+'.v' for name in (
            'IMMemoryNormalNetRunEndpoints', 'IMMemoryNetBankEndpoints',
            'IMMemoryGeneratedExecutionEndpoints', 'IMMemorySameExecutionEndpoints',
            'IMNoExceptionMemoryObservationBoundary'))
    plan = json.loads((ROOT/'verification/reports/pc-gpr-normal-net-final-kernel-plan.json').read_text())
    # Endpoints and boundaries must be tied to reviewed canonical snapshots, then
    # to the exact expanded source selected for kernel checking. Alias expansion
    # changes qualified names, so statement token checks above use canonical source.
    expected = dict(plan['required_boundary_source_hashes'])
    static_audit_path = ROOT/'verification/reports/final-normal-net-endpoint-static-audit.json'
    audit = json.loads(static_audit_path.read_text())
    if audit['status'] != 'static-source-review-passed-not-compile-or-kernel':
        raise RuntimeError('Missing successful static endpoint review')
    audited = {Path(row['source']).stem: row['sha256'] for row in audit['sources']}
    endpoint_names = ['OriginalPCAndGPRNormalNetConditional'] + (['IMMemoryNormalNetRunEndpoints'] if args.include_memory else [])
    for name in endpoint_names:
        if name not in audited:
            raise RuntimeError('Endpoint missing from static review: '+name)
        expected[name] = audited[name]
    binding = verify_reviewed_bindings(base, expected, args.transformation_report)
    binding['static_review_report_sha256'] = hashlib.sha256(static_audit_path.read_bytes()).hexdigest()
    (out/'reviewed-source-bindings.json').write_text(json.dumps(binding, indent=2)+'\n')
    # Only real generated endpoints are targets: imports are recursively checked together.
    report = args.reuse_manifest.resolve() if args.reuse_manifest else out/'closure-manifest.json'
    common = [sys.executable, str(SCRIPTS/'check-kernel-closure.py'),
              '--verification-root', str(base), '--output-dir', str(out/'kernel'),
              '--claim', 'Conditional generated PC45/GPR endpoints'+(' and memory79/80/82' if args.include_memory else '')+' under explicit supported_run; no unconditional assertion promotion.']
    if args.reuse_manifest is None:
        subprocess.run([*common, '--report', str(report), '--manifest-only', *targets], check=True)
    manifest = json.loads(report.read_text())
    actual = {row['source'] for row in manifest['artifacts']}
    missing = required - actual
    if missing:
        raise RuntimeError('Required actual endpoint/boundary dependencies absent: '+repr(sorted(missing)))
    if manifest['targets'] != targets or '-admit' in manifest['command'] or '-norec' in manifest['command']:
        raise RuntimeError('Invalid recursive kernel command')
    if not args.run_kernel:
        if args.reuse_manifest is not None:
            subprocess.run([*common, '--report', str(out/'reused-manifest-validation.json'),
                            '--reuse-manifest', str(report), '--manifest-only', *targets], check=True)
        print('Review ready: '+str(report)+'; kernel has not started.')
        return
    # New run makes and checks its own complete hash manifest; review output is retained.
    kernel_report = out/'kernel-validation.json'
    subprocess.run([*common, '--report', str(kernel_report), '--reuse-manifest', str(report), *targets], check=True)
    subprocess.run([sys.executable, str(SCRIPTS/'audit-kernel-artifacts.py'), str(kernel_report),
                    str(out/'kernel-artifact-audit.json')], check=True)


if __name__ == '__main__':
    main()
