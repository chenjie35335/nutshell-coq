#!/usr/bin/env python3
from pathlib import Path
import re,json
v=Path(__file__).resolve().parents[1];model=(v/'proof/NutCoreModel.v').read_text();decl={}
for i,t,w in re.findall(r'@(?:Swire|mk_freg) VarOrder.T \((\d+)%num\) \((Fuint|Fsint) (\d+)\)',model):decl[int(i)]=(t,int(w))
decl[2]=('Fuint',1)
fields={2}
for label in ['push']:
 fields.update(json.loads((v/f'reports/dut-queue-operand-slot0-{label}.json').read_text())['frontier'])
fields-= {2194,2191,2182,2179,2056}
s=(v/'proof/ReferenceAddPathFrontier.v').read_text();s=s[s.index('Lemma reference_frontier_initial_certificate'):]
s=s.replace('reference_add_type_frontier','queue_operand_push_type_frontier').replace('reference_frontier_','queue_operand_push_frontier_').replace('reference_add_frontier_types_in_view','queue_operand_push_types_in_view')
head='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathFrontier ActualFlatEdgeView.
Definition queue_operand_push_type_frontier : seq(VarOrder.T*fgtyp) := [::'''+ ';'.join(f'({i}%num,{decl[i][0]} {decl[i][1]})'for i in sorted(fields))+'].\n'
(v/'proof/DUTQueueOperandPushTypes.v').write_text(head+s)
