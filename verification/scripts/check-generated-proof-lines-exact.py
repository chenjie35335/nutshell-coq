#!/usr/bin/env python3
"""Byte-exact generated-model audit: permit only single-line original proofs."""
import argparse
import gzip
import hashlib
import json
import re
from pathlib import Path


def audit(baseline_path, generated_path, model_path):
    baseline_bytes = gzip.decompress(baseline_path.read_bytes())
    actual_bytes = generated_path.read_bytes()
    baseline = baseline_bytes.splitlines(keepends=True)
    actual = actual_bytes.splitlines(keepends=True)
    if len(baseline) != len(actual):
        raise RuntimeError('Generated line count changed')
    replacements = []
    for index, (old, new) in enumerate(zip(baseline, actual)):
        if old == new:
            continue
        ending = b'\r\n' if old.endswith(b'\r\n') else b'\n' if old.endswith(b'\n') else b''
        if old != b'Admitted.' + ending or not index:
            raise RuntimeError(f'Forbidden generated edit at line {index + 1}')
        previous = baseline[index - 1].rstrip(b'\r\n')
        match = re.fullmatch(rb'Lemma (lo_assert_[A-Za-z_0-9]+)[^\r\n]*', previous)
        if not match or not re.fullmatch(rb'Proof\. exact [A-Za-z_][A-Za-z_0-9.]*\. Qed\.' + re.escape(ending), new):
            raise RuntimeError(f'Forbidden proof replacement at line {index + 1}')
        replacements.append({'line': index + 1, 'lemma': match[1].decode(), 'proof': new.decode().rstrip()})
    # Match the existing generator's exact prefix convention, including its final newline.
    prefix = '\n'.join(baseline_bytes.decode().splitlines()).partition('Lemma lo_assert_')[0].encode()
    if model_path.read_bytes() != prefix:
        raise RuntimeError('NutCoreModel differs from the generated definition prefix')
    return {'status': 'passed', 'allowed_proof_replacements': replacements,
            'remaining_original_admissions': sum(line.rstrip(b'\r\n') == b'Admitted.' for line in actual),
            'baseline_sha256': hashlib.sha256(baseline_path.read_bytes()).hexdigest(),
            'generated_sha256': hashlib.sha256(actual_bytes).hexdigest(),
            'model_sha256': hashlib.sha256(model_path.read_bytes()).hexdigest(),
            'completion_delta': 0}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verification-root', type=Path, required=True)
    parser.add_argument('--baseline', type=Path)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    base = args.verification_root.resolve()
    result = audit(args.baseline or base/'baseline/NutCore.v.gz', base/'NutCore.v', base/'proof/NutCoreModel.v')
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))
