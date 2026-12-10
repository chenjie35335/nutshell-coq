#!/usr/bin/env python3
"""Apply the pinned two evaluator fixes; an exact already-applied state is a no-op."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT/'verification/patches/firrtl2coq-proof-semantics.json'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def apply(submodule, check_only=False):
    manifest = json.loads(MANIFEST.read_text())
    patch = ROOT/manifest['patch']
    if sha(patch.read_bytes()) != manifest['patch_sha256']:
        raise RuntimeError('Patch differs from the recorded SHA256')
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=submodule, text=True).strip()
    if head != manifest['submodule_base_head']:
        raise RuntimeError('Unexpected firrtl2coq HEAD: '+head)
    observed = {row['path']: sha((submodule/row['path']).read_bytes()) for row in manifest['targets']}
    if all(observed[row['path']] == row['after_sha256'] for row in manifest['targets']):
        return {'status': 'already_applied', 'submodule_head': head, 'source_sha256': observed,
                'patch_sha256': manifest['patch_sha256'], 'submodule_written': False}
    if not all(observed[row['path']] == row['before_sha256'] for row in manifest['targets']):
        raise RuntimeError('Target source hash differs from the pinned original or complete corrected state; refusing a mixed/modified tree')
    subprocess.run(['git', 'apply', '--check', '--', str(patch)], cwd=submodule, check=True)
    if check_only:
        return {'status': 'applicable', 'submodule_head': head, 'source_sha256': observed,
                'patch_sha256': manifest['patch_sha256'], 'submodule_written': False}
    subprocess.run(['git', 'apply', '--', str(patch)], cwd=submodule, check=True)
    after = {row['path']: sha((submodule/row['path']).read_bytes()) for row in manifest['targets']}
    if not all(after[row['path']] == row['after_sha256'] for row in manifest['targets']):
        raise RuntimeError('Applied target source SHA does not match pinned corrected semantics')
    return {'status': 'applied', 'submodule_head': head, 'source_sha256': after,
            'patch_sha256': manifest['patch_sha256'], 'submodule_written': True}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--submodule-root', type=Path, default=ROOT/'verification/firrtl2coq')
    parser.add_argument('--check-only', action='store_true')
    args = parser.parse_args()
    print(json.dumps(apply(args.submodule_root.resolve(), args.check_only)))
