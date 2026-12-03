#!/usr/bin/env python3
"""Extract actual Snode dependency cones of both ISU operand outputs."""
import re,json,hashlib
from pathlib import Path
v=Path(__file__).resolve().parents[1]
source=(v/'proof/NutCoreModel.v').read_text()
nodes={}
for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := \(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.$',source,re.M):
 nodes[int(m[2])]=(int(m[1]),m[3])
seen=set();front=set();order=[]
def visit(n):
 if n in seen:return
 if n not in nodes:front.add(n);return
 seen.add(n)
 pos,body=nodes[n]
 for r in re.findall(r'@Eref VarOrder.T \((\d+)%num\)',body):visit(int(r))
 order.append(pos)
for n in [46005,46004]:visit(n)
s=(v/'proof/ReferenceDecodeNodes.v').read_text().replace('reference_decode','dut_isu_operand')
s=re.sub(r'Definition dut_isu_operand_positions : seq nat := .*?\.', 'Definition dut_isu_operand_positions : seq nat := [::'+';'.join(map(str,order))+'].',s,count=1)
s=re.sub(r'Definition dut_isu_operand_statements : seq AMC.stmt := .*?\.', 'Definition dut_isu_operand_statements : seq AMC.stmt := [::'+';'.join('lo_module_0_stmt_'+str(i) for i in order)+'].',s,count=1)
(v/'proof/DUTISUOperandNodes.v').write_text(s)
s=(v/'proof/ReferenceDecodeView.v').read_text().replace('ReferenceDecodeNodes','DUTISUOperandNodes').replace('reference_decode','dut_isu_operand')
(v/'proof/DUTISUOperandView.v').write_text(s)
report=dict(model_sha256=hashlib.sha256(source.encode()).hexdigest(),targets=[46005,46004],node_count=len(order),positions=order,frontier=sorted(front),contains_validif=any('Evalidif' in nodes[n][1] for n in seen))
report['validif_nodes']=[dict(position=nodes[n][0],body=nodes[n][1]) for n in sorted(seen) if 'Evalidif' in nodes[n][1]]
(v/'reports/dut-isu-operand-nodes.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:val for k,val in report.items() if k!='positions'}))
