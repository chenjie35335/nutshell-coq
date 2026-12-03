#!/usr/bin/env python3
"""Cross-check the actual generated pending-target/initial-known key inventory.

This is diagnostic only: NutCoreStatic.v computes its certificate directly on
the generated Coq AST, and proves its consequences through FastKeyCertificates.
No Python output, hash or expected count is used as a Coq hypothesis.
"""
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

V = Path(__file__).resolve().parents[1]
p = V / 'proof/NutCoreModel.v'
s = p.read_text()
id_pattern = r'\((\d+)%num\)'
statements = []
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$', s, re.M):
    ast = m[2]
    kind = re.match(r'\(@(\w+)', ast)[1]
    identifiers = [int(x) for x in re.findall(id_pattern, ast)]
    statements.append((int(m[1]), kind, identifiers, ast))
registers = [ids[0] for _, kind, ids, _ in statements if kind == 'Sreg']
reg_set = set(registers)
inputs = [int(m[1]) for m in re.finditer(
    r'^Definition lo_module_0_port_\d+ .* := \(@Finput VarOrder.T ' + id_pattern, s, re.M)]
targets = []
for index, kind, ids, ast in statements:
    if kind in ('Snode', 'Sfcnct', 'Sinvalid'):
        if kind == 'Snode' or ids[0] not in reg_set:
            targets.append(ids[0])
    elif kind == 'Smem':
        for m in re.finditer(r'\(@mk_freader_port VarOrder.T ' + id_pattern + r' ' + id_pattern, ast):
            targets.append(int(m[2]))
    elif kind in ('Swire', 'Sreg', 'Sskip'):
        pass
    else:
        raise SystemExit(f'Unsupported diagnostic statement {index}: {kind}')
known = inputs + registers
duplicates = sorted(key for key, count in Counter(targets).items() if count > 1)
intersection = sorted(set(targets) & set(known))
result = dict(model_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
              statements=len(statements), input_keys=len(inputs), register_keys=len(registers),
              initial_known_keys=len(known), pending_targets=len(targets),
              duplicate_pending_targets=duplicates, pending_known_intersection=intersection,
              status='diagnostic cross-check; authoritative certificate is the kernel-checked NutCoreStatic theorem')
print(json.dumps(result, indent=2))
if duplicates or intersection:
    raise SystemExit(1)
