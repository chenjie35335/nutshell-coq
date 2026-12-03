#!/usr/bin/env python3
from pathlib import Path
v=Path(__file__).resolve().parents[1]
import json
fields={int(k):w for k,w in json.loads((v/'reports/dut-issue-control-bindings.json').read_text())['frontier'].items()}
s=(v/'proof/ReferenceAddPathFrontier.v').read_text();s=s[s.index('Lemma reference_frontier_initial_certificate'):]
s=s.replace('reference_add_type_frontier','dut_issue_control_type_frontier').replace('reference_frontier_','dut_issue_frontier_').replace('reference_add_frontier_types_in_view','dut_issue_control_types_in_view')
head='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathFrontier ActualFlatEdgeView.
Definition dut_issue_control_type_frontier : seq (VarOrder.T*fgtyp) := [::'''+ ';'.join(f'({i}%num,Fuint {w})'for i,w in fields.items())+'].\n'
(v/'proof/DUTIssueControlTypes.v').write_text(head+s)
