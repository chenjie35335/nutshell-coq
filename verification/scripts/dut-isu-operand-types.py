#!/usr/bin/env python3
import re,json
from pathlib import Path
v=Path(__file__).resolve().parents[1];source=(v/'proof/NutCoreModel.v').read_text();r=json.loads((v/'reports/dut-isu-operand-nodes.json').read_text())
widths={int(m[1]):int(m[2]) for m in re.finditer(r'@(?:Swire|mk_freg) VarOrder.T \((\d+)%num\) \(Fuint (\d+)\)',source)}
front=[(n,widths[n]) for n in r['frontier']]
paths=(v/'proof/DUTAddRFPaths.v').read_text();targets=set()
for line in paths.splitlines():
 if 'RefNode ' in line:
  targets.update(map(int,re.findall(r'\((\d+)%num\)',line.split('RefNode ')[1])))
 if line.startswith('MuxNode '):
  targets.add(int(re.search(r'MuxNode \((\d+)%num\)',line)[1]))
  targets.update(map(int,re.findall(r'\((\d+)%num\)',line)[-2:]))
s=(v/'proof/ReferenceAddPathTypes.v').read_text().replace('reference_add','dut_isu_operand')
s=s[:s.index('Theorem dut_isu_operand_carry65')]
s=re.sub(r'Definition dut_isu_operand_wide_targets.*?Lemma dut_isu_operand_type_flow_certificate', 'Lemma dut_isu_operand_type_flow_certificate',s,flags=re.S)
for name,typ,items in [('frontier','seq (VarOrder.T * fgtyp)',[f'({n}%num,Fuint {w})' for n,w in front]),('nodes','seq (fstmt VarOrder.T)',['lo_module_0_stmt_'+str(i) for i in r['positions']]),('targets','seq VarOrder.T',[f'{n}%num' for n in sorted(targets)])]:
 s=re.sub(r'Definition dut_isu_operand_type_'+name+r' : .*?\n',f'Definition dut_isu_operand_type_{name} : {typ} := [::'+ ';'.join(items)+'].\n',s,count=1)
s+='Print Assumptions dut_isu_operand_types_from_formal_node_equations.\n'
(v/'proof/DUTISUOperandTypes.v').write_text(s)
s=(v/'proof/ReferenceADDOperandView.v').read_text().replace('ReferenceADDOperandPaths','DUTAddRFPaths').replace('reference_add_operand','dut_add_rf').replace('reference_operand','dut_rf')
(v/'proof/DUTAddRFView.v').write_text(s)
print(len(front),len(targets))
