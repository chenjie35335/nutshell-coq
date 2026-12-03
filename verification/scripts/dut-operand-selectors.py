#!/usr/bin/env python3
import re
from pathlib import Path
v=Path(__file__).resolve().parents[1];source=(v/'proof/NutCoreModel.v').read_text()
nodes={int(m[2]):(int(m[1]),m[3]) for m in re.finditer(r'^Definition lo_module_0_stmt_(\d+) : fstmt VarOrder.T := \(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.$',source,re.M)}
front={46007:'(Fuint 1,[::ex1])',46181:'(Fuint 1,[::wb1])',46006:'(Fuint 1,[::ex2])',46130:'(Fuint 1,[::wb2])',8103:'(Fuint 1,[::false])',8102:'(Fuint 1,[::false])',8099:'(Fuint 5,from_nat 5 2)',8098:'(Fuint 5,from_nat 5 3)'}
targets={46144:'false',46142:'wb1 && ~~ex1',46141:'~~ex1 && ~~wb1',46146:'false',46093:'false',46092:'wb2 && ~~ex2',46091:'~~ex2 && ~~wb2',46095:'false'}
seen=set();order=[]
def visit(n):
 if n in front or n in seen:return
 assert n in nodes,n
 seen.add(n);pos,body=nodes[n]
 for x in re.findall(r'@Eref VarOrder.T \((\d+)%num\)',body):visit(int(x))
 order.append(pos)
for n in targets:visit(n)
s=(v/'proof/DUTAddWenFlow.v').read_text().split('Definition dut_add_wen_nodes')[0]
s+='Definition dut_operand_selector_nodes : seq LoCircuit.LoCircuit.stmt := [::'+';'.join(f'lo_module_0_stmt_{x}' for x in order)+'].\n'
s+='Definition dut_operand_selector_frontier (ex1 wb1 ex2 wb2:bool) := [::'+';'.join(f'({n}%num,{val})' for n,val in front.items())+'].\n'
for n,val in targets.items():
 s+=f'''Lemma selector_{n}_certificate ex1 wb1 ex2 wb2 :
 WFT.check_typed_value_target ({n}%num) (Fuint 1) [::{val}]
 (WFV.run_value_flow (dut_operand_selector_frontier ex1 wb1 ex2 wb2) dut_operand_selector_nodes) = true.
Proof. destruct ex1,wb1,ex2,wb2; vm_compute; reflexivity. Qed.
Theorem selector_{n}_value choices phase path te store ex1 wb1 ex2 wb2 :
 WFV.frontier_facts te store (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 List.Forall (WFV.actual_node_equation choices phase path te store) dut_operand_selector_nodes ->
 TE.vtyp ({n}%num) te = Fuint 1 /\\ Store.acc ({n}%num) store = [::{val}].
Proof. move=> Frontiers Equations.
 exact (WFT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations (selector_{n}_certificate ex1 wb1 ex2 wb2)). Qed.
Print Assumptions selector_{n}_value.
'''
(v/'proof/DUTOperandSelectors.v').write_text(s)
print('selector nodes:',len(order))
