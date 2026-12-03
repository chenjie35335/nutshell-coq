#!/usr/bin/env python3
from pathlib import Path
import re,json
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text();nodes={};decl={}
for p,i,b in re.findall(r'^Definition lo_module_0_stmt_(\d+).*? := \(@Snode VarOrder.T \((\d+)%num\) (.*)\)\.$',model,re.M):nodes[int(i)]=(int(p),b)
for i,t,w in re.findall(r'@(?:Swire|mk_freg) VarOrder.T \((\d+)%num\) \((Fuint|Fsint) (\d+)\)',model):decl[int(i)]=(t,int(w))
decl.update({2194:('Fuint',5),2191:('Fuint',1),2182:('Fuint',7),2179:('Fuint',3),2056:('Fuint',64)})
params={}
s='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ValueFlowCertificates ValueFlowTypedTargets.
Module QVF:=ValueFlowCertificates.ValueFlowCertificates.
Module QVT:=ValueFlowTypedTargets.ValueFlowTypedTargets.
'''
for label,targets,fixed,expected in [
 ('push',[846,849,834,837,972,847,850,835,838,973],{314:0,1332:1,1330:1,2221:0,2223:1,3342:1,3343:1,3346:64,3347:0,3388:3211443},{846:(7,64),849:(3,0),834:(5,1),837:(1,1),972:(64,3211443),847:(7,0),850:(3,0),835:(5,0),838:(1,0),973:(64,0)}),
 ('pop',[1209,1211,1201,1203,1293],{312:0,2194:1,2191:1,2182:64,2179:0,2056:3211443},{1209:(7,64),1211:(3,0),1201:(5,1),1203:(1,1),1293:(64,3211443)})]:
 seen=set();leaves=set();ordered=[]
 def visit(i):
  if i in seen:return
  seen.add(i)
  if i not in nodes or (label=='pop' and nodes[i][1].startswith('(@Evalidif')):leaves.add(i);return
  p,b=nodes[i]
  for j in map(int,re.findall(r'@Eref VarOrder.T \((\d+)%num\)',b)):visit(j)
  ordered.append([i,p])
 for i in targets:visit(i)
 unknown=sorted(leaves-set(fixed));assert set(fixed)<=leaves
 par=' '.join('w'+str(i) for i in unknown);args=' '.join('w'+str(i)for i in unknown)
 params[label]=unknown
 s+=f'Definition queue_slot0_{label}_nodes : seq LoCircuit.LoCircuit.stmt := [::'+ ';'.join('lo_module_0_stmt_'+str(p)for _,p in ordered)+'].\n'
 fields=[]
 for i in sorted(leaves):
  t,w=decl[i];word=f'from_nat {w} {fixed[i]}'if i in fixed else'w'+str(i)
  fields.append(f'({i}%num,({t} {w},{word}))')
 s+=f'Definition queue_slot0_{label}_frontier ({par}:bits) := [::'+ ';'.join(fields)+'].\n'
 s+=f'Definition queue_slot0_{label}_targets := [::'+ ';'.join(f'({i}%num,(Fuint {w},from_nat {w} {n}))'for i,(w,n)in expected.items())+'].\n'
 s+=f'''Lemma queue_slot0_{label}_certificate ({par}:bits) :
 all(fun target=>QVT.check_typed_value_target target.1 target.2.1 target.2.2
 (QVF.run_value_flow (queue_slot0_{label}_frontier {args}) queue_slot0_{label}_nodes)) queue_slot0_{label}_targets=true.
Proof. vm_compute. reflexivity. Qed.
Theorem queue_slot0_{label}_from_frontiers choices phase path te store ({par}:bits) :
 QVF.frontier_facts te store (queue_slot0_{label}_frontier {args}) ->
 List.Forall(QVF.actual_node_equation choices phase path te store) queue_slot0_{label}_nodes ->
 forall identifier typ word,List.In(identifier,(typ,word)) queue_slot0_{label}_targets ->
 TE.vtyp identifier te=typ /\\ Store.acc identifier store=word.
Proof.
 move=> Frontiers Equations identifier typ word Member.
 apply(QVT.checked_typed_value_target_sound _ _ _ _ _ choices phase path te store Frontiers Equations).
 exact(LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ (queue_slot0_{label}_certificate {args}) Member).
Qed.
Print Assumptions queue_slot0_{label}_certificate.
Print Assumptions queue_slot0_{label}_from_frontiers.
'''
 (v/f'reports/dut-queue-slot0-{label}.json').write_text(json.dumps({'nodes':ordered,'frontier':sorted(leaves),'fixed_values':fixed,'arbitrary_word_parameters':unknown,'targets':expected},indent=2)+'\n')
 print(label,len(ordered),'arbitrary',len(unknown))
(v/'proof/DUTQueueSlot0Flow.v').write_text(s)
