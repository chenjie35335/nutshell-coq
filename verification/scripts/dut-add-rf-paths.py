#!/usr/bin/env python3
import re,json
from pathlib import Path
v=Path(__file__).resolve().parents[1];source=(v/'proof/NutCoreModel.v').read_text()
nodes={int(m[2]):(int(m[1]),m[3]) for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := \(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.$',source,re.M)}
s=(v/'proof/ReferenceADDOperandPaths.v').read_text().split('Definition reference_add_operand2_edges')[0]
report=[]
for index,start,idx in [(2,46145,8099),(3,46094,8098)]:
 n=start;edges=[];positions=[]
 while n in nodes:
  pos,body=nodes[n];positions.append(pos)
  r=re.fullmatch(r'\(@Eref VarOrder.T \((\d+)%num\)\)',body)
  if r:
   nxt=int(r[1]);edges.append(f'RefNode ({n}%num) ({nxt}%num)');n=nxt;continue
  m=re.fullmatch(r'\(@Emux VarOrder.T (.*) \(@Eref VarOrder.T \((\d+)%num\)\) \(@Eref VarOrder.T \((\d+)%num\)\)\)',body)
  assert m,(n,body)
  cond,a,b=m.groups();a=int(a);b=int(b)
  assert f'(@Eref VarOrder.T ({idx}%num))' in cond
  bits=re.search(r'\[:: (.*?)\]',cond)[1].split('; ');k=sum((x=='true')<<i for i,x in enumerate(bits))
  selected=k==index;edges.append(f'MuxNode ({n}%num) {cond} ({a}%num) ({b}%num) {str(selected).lower()}');n=a if selected else b
 name=f'dut_add_rf{index}'
 s+=f'Definition {name}_edges : seq selected_edge := [::'+ ';\n'.join(edges)+'].\n'
 s+=f'Definition {name}_positions : seq nat := [::'+ ';'.join(map(str,positions))+'].\n'
 s+=f'''Lemma {name}_actual_ast : map edge_statement {name}_edges = map (nth (@Sskip VarOrder.T) lo_module_0_stmts) {name}_positions.
Proof. vm_compute. reflexivity. Qed.
Lemma {name}_connected : path_connected ({start}%num) ({n}%num) {name}_edges.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem {name}_path_value choices phase path te store :
 List.Forall (edge_ready choices phase path te store) {name}_edges ->
 Store.acc ({start}%num) store = DAC.fit (Fuint 64) (Store.acc ({n}%num) store).
Proof. move=> Ready. exact (selected_path_value choices phase path te store _ _ ({n}%num) Ready {name}_connected). Qed.
Print Assumptions {name}_path_value.
'''
 report.append(dict(index=index,start=start,end=n,positions=positions))
(v/'proof/DUTAddRFPaths.v').write_text(s)
c=(v/'proof/ReferenceADDOperandConditions.v').read_text().replace('ReferenceADDOperandPaths','DUTAddRFPaths').replace('reference_add_operand','dut_add_rf').replace('21679','8099').replace('36247','8098')
(v/'proof/DUTAddRFConditions.v').write_text(c)
(v/'reports/dut-add-rf-paths.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
