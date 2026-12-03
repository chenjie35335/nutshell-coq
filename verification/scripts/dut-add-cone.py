#!/usr/bin/env python3
"""Locate and audit the actual NutCore ADD/ADDI adder cone.

This is source-to-AST provenance, not a retirement or architectural refinement
proof. --check checks the manually proved contract's exact AST selection.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

V = Path(__file__).resolve().parents[1]
ROOT = V.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
model = (V / 'proof/NutCoreModel.v').read_text()
flat = (V / 'NutCore.lo.fir').read_text()
ids = {name.split(':', 1)[1]: int(identifier)
       for identifier, name in (line.split('\t', 1)
           for line in (V / 'reports/identifiers.tsv').read_text().splitlines())
       if name.startswith('NutCore:')}
frontier = ['backend_exu_alu_io_in_bits_func',
            'backend_exu_alu_io_in_bits_src1', 'backend_exu_alu_io_in_bits_src2']
names = ['backend_exu_alu__isAdderSub_T', 'backend_exu_alu_isAdderSub',
         'backend_exu_alu__adderRes_T', 'backend_exu_alu__adderRes_T_1',
         'backend_exu_alu__adderRes_T_2', 'backend_exu_alu__adderRes_T_3',
         'backend_exu_alu__adderRes_T_4', 'backend_exu_alu_adderRes']
statements = {}
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := (.*)\.$', model, re.M):
    position, ast = int(m[1]), m[2]
    declaration = re.match(r'\(@(Snode|Swire) VarOrder.T \((\d+)%num\)', ast)
    if declaration:
        statements[int(declaration[2])] = dict(position=position, kind=declaration[1], ast=ast)
records = []
for name in frontier + names:
    identifier = ids[name]
    source = next((dict(line=line, text=text.strip())
        for line, text in enumerate(flat.splitlines(), 1)
        if re.match(r'\s*(?:node|wire) ' + re.escape(name) + r'(?: =| :)', text)), None)
    assert source is not None, name
    records.append(dict(name=name, id=identifier, **statements[identifier], source=source))
positions = [record['position'] for record in records if record['name'] in names]
if args.check:
    proof = (V / 'proof/DUTAdd64Cone.v').read_text()
    selected = re.search(r'Definition dut_add64_cone_stmts : seq DAC.stmt :=\s*\[::(.*?)\]\.', proof, re.S)
    assert selected is not None
    actual = [int(n) for n in re.findall(r'lo_module_0_stmt_(\d+)', selected[1])]
    assert actual == positions, (actual, positions)
    assert 'Theorem dut_add64_adder_contract' in proof
    assert 'Abort.' not in proof and 'Admitted.' not in proof
isa = (ROOT / 'src/main/scala/nutcore/isa/RVI.scala').read_text()
assert re.search(r'ADDI\s*-> List\(InstrI, FuType.alu, ALUOpType.add\)', isa)
assert re.search(r'ADD\s*-> List\(InstrR, FuType.alu, ALUOpType.add\)', isa)
print(json.dumps(dict(
    source_sha256={str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in [V / 'NutCore.lo.fir', V / 'proof/NutCoreModel.v',
          ROOT / 'src/main/scala/nutcore/backend/fu/ALU.scala',
          ROOT / 'src/main/scala/nutcore/isa/RVI.scala',
          ROOT / 'riscv-spec-core/src/main/scala/rvspeccore/core/spec/instset/IBase.scala']},
    frontier=frontier, selected_func=64, instruction_classes=['ADD', 'ADDI'],
    reference_operation='64-bit low word of unsigned extended addition of the selected operands',
    internal_widths=[1, 1, 1, 64, 64, 65, 66, 65], cone=records,
    scope='Local actual driver-equation contract; operand selection, commit and RF correspondence remain separate'), indent=2))
