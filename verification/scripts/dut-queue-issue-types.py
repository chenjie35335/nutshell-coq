#!/usr/bin/env python3
from pathlib import Path
v=Path(__file__).resolve().parents[1]
fields={8336:7,8100:7,1210:7,8337:3,8101:3,1212:3,8332:5,8096:5,1202:5,8333:1,8097:1,1204:1,8378:64,8142:64,1294:64}
s=(v/'proof/ReferenceAddPathFrontier.v').read_text();s=s[s.index('Lemma reference_frontier_initial_certificate'):]
s=s.replace('reference_add_type_frontier','queue_issue_type_frontier').replace('reference_frontier_','queue_issue_frontier_').replace('reference_add_frontier_types_in_view','queue_issue_types_in_view')
head='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathFrontier ActualFlatEdgeView.
Definition queue_issue_type_frontier : seq (VarOrder.T*fgtyp) := [::'''+ ';'.join(f'({i}%num,Fuint {w})'for i,w in fields.items())+'].\n'
(v/'proof/DUTQueueIssueTypes.v').write_text(head+s)
