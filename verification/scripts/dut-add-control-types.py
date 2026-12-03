#!/usr/bin/env python3
from pathlib import Path
v=Path(__file__).resolve().parents[1]
fields={48349:12,48372:1,48390:64,48497:1,7951:1,7963:1,7967:3,8009:1,41523:1,41526:1,41787:1,41798:1,7594:7,7596:3,7586:5,41617:7,7962:5,48462:7,48463:3,48458:5,48459:1}
s=(v/'proof/ReferenceAddPathFrontier.v').read_text();s=s[s.index('Lemma reference_frontier_initial_certificate'):]
s=s.replace('reference_add_type_frontier','dut_add_control_type_frontier').replace('reference_frontier_','dut_control_frontier_').replace('reference_add_frontier_types_in_view','dut_add_control_types_in_view')
head='''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathFrontier ActualFlatEdgeView.
Definition dut_add_control_type_frontier : seq (VarOrder.T*fgtyp) := [::'''+ ';'.join(f'({i}%num,Fuint {w})'for i,w in fields.items())+'].\n'
(v/'proof/DUTAddControlTypes.v').write_text(head+s)
