#!/usr/bin/env python3
"""Reuse the checked frontier-frame construction for fetch architectural fields.
The generated per-chunk Boolean certificates, not this script, are trusted.
"""
from pathlib import Path
root = Path(__file__).resolve().parents[1]
s = (root/'proof/ReferenceAddPathFrontier.v').read_text()
s = s[s.index('Lemma reference_frontier_initial_certificate'):]
s = s.replace('reference_add_type_frontier', 'fetch_arch_type_frontier')
s = s.replace('reference_frontier_', 'fetch_frontier_')
s = s.replace('reference_add_frontier_types_in_view', 'reference_fetch_frontier_types_in_view')
head = '''From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel FastLoSegments NutCoreSegmentCertificates TypeFlowCertificates ReferenceAddPathFrontier ActualFlatEdgeView.
Definition fetch_arch_type_frontier : seq (VarOrder.T*fgtyp) := [::(9626%num,Fuint 2);(9650%num,Fuint 64)].
'''
(root/'proof/ReferenceFetchFrontierTypes.v').write_text(head+s)
