#!/usr/bin/env python3
from pathlib import Path
import re,json
v=Path(__file__).resolve().parents[1];s=(v/'proof/NutCoreModel.v').read_text();nodes={}
names={int(a):b for a,b in(l.rstrip().split('\t',1)for l in(v/'reports/identifiers.tsv').open())}
for p,i,b in re.findall(r'^Definition lo_module_0_stmt_(\d+).*? := \(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.$',s,re.M):nodes[int(i)]=(int(p),b)
seen=set();leaves=set();ordered=[]
def visit(i):
 if i in seen:return
 seen.add(i)
 if i not in nodes:leaves.add(i);return
 p,b=nodes[i]
 for j in map(int,re.findall(r'@Eref VarOrder.T \((\d+)%num\)',b)):visit(j)
 ordered.append([i,p])
for i in [49911,49910,49907,49906]:visit(i)
assert leaves <= {48349,48372,48390,48497}
(v/'reports/dut-add-operand-decoder-dependencies.json').write_text(json.dumps({'targets':[49911,49910,49907,49906],'nodes':ordered,'frontier':[{'id':i,'name':names[i]}for i in sorted(leaves)]},indent=2)+'\n')
text='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
Module DVF := ValueFlowCertificates.ValueFlowCertificates.
Module DVT := ValueFlowTypedTargets.ValueFlowTypedTargets.
Definition dut_add_operand_decoder_nodes : seq LoCircuit.LoCircuit.stmt := [::'''+ ';'.join('lo_module_0_stmt_'+str(p)for _,p in ordered)+'''].
Definition dut_add_operand_decoder_frontier := [::(48349%num,(Fuint 12,from_nat 12 0));(48372%num,(Fuint 1,[::false]));(48390%num,(Fuint 64,from_nat 64 3211443));(48497%num,(Fuint 1,[::false]))].
Definition dut_add_operand_decoder_targets := [::(49911%num,(Fuint 1,[::false]));(49910%num,(Fuint 1,[::false]));(49907%num,(Fuint 5,from_nat 5 2));(49906%num,(Fuint 5,from_nat 5 3))].
Lemma dut_add_operand_decoder_certificate :
 all (fun target => DVT.check_typed_value_target target.1 target.2.1 target.2.2
 (DVF.run_value_flow dut_add_operand_decoder_frontier dut_add_operand_decoder_nodes)) dut_add_operand_decoder_targets = true.
Proof. vm_compute. reflexivity. Qed.
Theorem dut_add_operand_decoder_from_frontiers choices phase path te store :
 DVF.frontier_facts te store dut_add_operand_decoder_frontier ->
 List.Forall (DVF.actual_node_equation choices phase path te store) dut_add_operand_decoder_nodes ->
 forall identifier typ word, List.In (identifier,(typ,word)) dut_add_operand_decoder_targets ->
 TE.vtyp identifier te = typ /\\ Store.acc identifier store = word.
Proof.
 move=> Frontiers Equations identifier typ word Member.
 apply (DVT.checked_typed_value_target_sound dut_add_operand_decoder_frontier dut_add_operand_decoder_nodes identifier typ word choices phase path te store Frontiers Equations).
 exact (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ dut_add_operand_decoder_certificate Member).
Qed.
Print Assumptions dut_add_operand_decoder_certificate.
Print Assumptions dut_add_operand_decoder_from_frontiers.
'''
(v/'proof/DUTAddOperandDecodeFlow.v').write_text(text)
print('nodes',len(ordered))
