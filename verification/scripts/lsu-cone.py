#!/usr/bin/env python3
"""Audit actual LSU assertion 98 dependency AST; Python output is not a proof."""
import argparse
import hashlib
import json
import re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
parser.add_argument('--directory', type=Path, help='Alternate export directory containing NutCoreModel.v and identifiers.tsv')
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
export = args.directory
model = ((export / 'NutCoreModel.v') if export else (root / 'proof/NutCoreModel.v')).read_text()
flat = ((export / 'NutCore.lo.fir') if export else (root / 'NutCore.lo.fir')).read_text()
ids = {int(i): name.split(':', 1)[1] for i, name in
       (line.split('\t', 1) for line in ((export / 'identifiers.tsv') if export else (root / 'reports/identifiers.tsv')).read_text().splitlines())
       if name.startswith('NutCore:')}
statements = {int(m[1]): m[2] for m in re.finditer(
    r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$', model, re.M)}
names = ['backend_exu_lsu__atomReq_T', 'backend_exu_lsu_atomReq', 'backend_exu_lsu__amoReq_T', 'backend_exu_lsu__amoReq_T_1', 'backend_exu_lsu__amoReq_T_2', 'backend_exu_lsu__amoReq_T_3', 'backend_exu_lsu__amoReq_T_4', 'backend_exu_lsu__amoReq_T_5', 'backend_exu_lsu__amoReq_T_6', 'backend_exu_lsu_amoReq', 'backend_exu_lsu__lrReq_T', 'backend_exu_lsu_lrReq', 'backend_exu_lsu__scReq_T', 'backend_exu_lsu_scReq', 'backend_exu_lsu__T_2', 'backend_exu_lsu__T_3', 'backend_exu_lsu__T_4', 'backend_exu_lsu__T_5', 'backend_exu_lsu__T_6', 'backend_exu_lsu__T_7', 'backend_exu_lsu__T_8']
by_name = {name: ident for ident, name in ids.items()}
by_sink = {int(re.match(r'\(@Snode VarOrder.T \((\d+)%num\)', ast)[1]): index for index, ast in statements.items() if ast.startswith('(@Snode ')}
positions = [by_sink[by_name[name]] for name in names]
records = []
for index in positions:
    ast = statements[index]
    sink = int(re.match(r'\(@Snode VarOrder.T \((\d+)%num\)', ast)[1])
    refs = [int(i) for i in re.findall(r'\(@Eref VarOrder.T \((\d+)%num\)\)', ast)]
    records.append(dict(position=index, id=sink, name=ids[sink], refs=refs, ast=ast))
frontier = sorted({i for row in records for i in row['refs']} - {row['id'] for row in records})
assert len(frontier) == 2, frontier
predicate = by_name['backend_exu_lsu__T_8']
assert re.search(r'^Definition lo_assert_98_predicate .* := (.*)\.$', model, re.M)[1] == f'(@Eref VarOrder.T ({predicate}%num))'
assert 'Definition lo_assert_backend_exu_lsu_assert_98 (' in model
if args.check:
    proof = (root / 'proof/LSUClassificationCone.v').read_text()
    selected = re.search(r'Definition lsu_cone_stmts : seq C.stmt :=\s*\[:: (.*?)\]\.', proof, re.S)[1]
    assert [int(i) for i in re.findall(r'lo_module_0_stmt_(\d+)', selected)] == positions
    assert not re.search(r'\b(?:Admitted|Axiom|Abort|native_cast_no_check)\b', proof)
print(json.dumps(dict(low_firrtl_sha256=hashlib.sha256(flat.encode()).hexdigest(),
                     model_sha256=hashlib.sha256(model.encode()).hexdigest(),
                     original_label='backend_exu_lsu_assert', generated_index=98,
                     predicate=predicate, frontier=[dict(id=i, name=ids[i]) for i in frontier],
                     cone=records,
                     boundary='This JSON is an AST certificate; completed runtime/canonical bridges are audited separately in proof/LSU98.md.'), indent=2))
