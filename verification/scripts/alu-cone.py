#!/usr/bin/env python3
"""Audit the actual flattened ALU encoding-assertion cone, never a rewritten model.

Prints source names, IDs, generated AST positions and declarations. The frontier
is deliberately the ALU instruction/valid input wires; it does not claim those
wires are reachable observations. --check also verifies the Coq certificate's
selected statement list, predicate and generated-assertion index.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

V = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
model = (V / 'proof/NutCoreModel.v').read_text()
flat = (V / 'NutCore.lo.fir').read_text()
ids = {name.split(':', 1)[1]: int(i) for i, name in
       (line.split('\t', 1) for line in (V / 'reports/identifiers.tsv').read_text().splitlines())
       if name.startswith('NutCore:')}
statements = {}
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$', model, re.M):
    i, ast = int(m[1]), m[2]
    sink = re.match(r'\(@(Snode|Swire) VarOrder.T \((\d+)%num\)', ast)
    if sink:
        statements[int(sink[2])] = dict(position=i, kind=sink[1], ast=ast)
frontier = ['backend_exu_alu_io_cfIn_instr', 'backend_exu_alu_io_in_valid']
names = ['backend_exu_alu__isRVC_T', 'backend_exu_alu_isRVC',
         'backend_exu_alu__T_2', 'backend_exu_alu__T_3',
         'backend_exu_alu__T_4', 'backend_exu_alu__T_5', 'backend_exu_alu__T_6']
records = []
for name in frontier + names:
    ident = ids[name]
    stmt = statements[ident]
    source = next((dict(line=i, text=line.strip()) for i, line in enumerate(flat.splitlines(), 1)
                   if re.match(r'\s*(?:node|wire) ' + re.escape(name) + r'(?: =| :)', line)), None)
    assert source is not None, name
    records.append(dict(name=name, id=ident, **stmt, source=source))
prop = re.search(r'Definition lo_assert_backend_exu_alu_assert_(\d+) \(', model)
assert prop is not None
index = int(prop[1])
pred = re.search(r'^Definition lo_assert_' + str(index) + r'_predicate .* := (.*)\.$', model, re.M)[1]
assert pred == f'(@Eref VarOrder.T ({ids[names[-1]]}%num))'
positions = [r['position'] for r in records if r['name'] in names]
if args.check:
    proof = (V / 'proof/ALUEncodingCone.v').read_text()
    selected = re.search(r'Definition alu_cone_stmts : seq C.stmt :=\s*\[:: (.*?)\]\.', proof, re.S)
    assert selected is not None
    actual = [int(n) for n in re.findall(r'lo_module_0_stmt_(\d+)', selected[1])]
    assert actual == positions, (actual, positions)
    assert f'lo_assert_{index}_predicate' in proof
print(json.dumps(dict(
    low_firrtl_sha256=hashlib.sha256(flat.encode()).hexdigest(),
    model_sha256=hashlib.sha256(model.encode()).hexdigest(),
    original_label='backend_exu_alu_assert', generated_index=index,
    theorem=f'lo_assert_backend_exu_alu_assert_{index}_valid',
    predicate=pred, frontier=frontier, cone=records,
    status='AST/source certificate only; execution-to-node-equations is not established'), indent=2))
