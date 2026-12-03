#!/usr/bin/env python3
"""Audit the recorded reference RF hold slices against the current generated AST.

This audit is descriptive. Coq independently checks AST identity, guards, types,
selected-edge semantics and actual-execution adapters.
"""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parents[1]
model = (root / 'proof/NutCoreModel.v').read_bytes()
data = json.loads((root / 'reports/reference-add-rf-hold-dependencies.json').read_text())
assert hashlib.sha256(model).hexdigest() == data['model_sha256'], 'model changed'
rows = {}
for line in model.decode().splitlines():
    match = re.match(r'Definition lo_module_0_stmt_(\d+).*?\(@(Snode|Sfcnct) VarOrder.T \((\d+)%num\) (.*)\)\.', line)
    if match:
        position, kind, sink, expression = match.groups()
        rows[int(position)] = (kind, int(sink), expression)
for source, target in [('9910', 9759), ('9908', 9757)]:
    current = int(source)
    for edge in data['paths'][source]:
        actual = rows[edge['position']]
        assert actual == (edge['kind'], edge['sink'], edge['expr'])
        assert edge['sink'] == current
        refs = [int(value) for value in re.findall(r'@Eref VarOrder.T \((\d+)%num\)', edge['expr'])]
        payloads = refs[-2:] if edge['expr'].startswith('(@Emux') else refs
        assert edge['selected'] in payloads
        current = edge['selected']
    assert current == target
known = {9772, 14936}
for sink, position in data['nodes']:
    kind, actual_sink, expression = rows[position]
    assert kind == 'Snode' and actual_sink == sink
    assert all(int(ref) in known for ref in re.findall(r'@Eref VarOrder.T \((\d+)%num\)', expression))
    known.add(sink)
assert set(data['unknown_guards']) <= known
print('reference RF hold AST slices and guard dependency order match the model')
