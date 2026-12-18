From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone MscratchWriteOwnerZero.
From NutFixed Require Import UpdatedStatic TLBExecution CheckerRows CheckerSnapshot CheckerWiring
 PCPortRegisters CSRPortCursorBase EventPortCommitRegisters.
From NutFixed Require Import EventPortCommit.
From NutFixed Require Import ForwardNodes CSRPortEntryRegister RFPortJointEntry.
Module RFJointEntryHistory.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortEntryRegister.CSRPortEntryRegister.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma width7679 {choices phase states st te} (snap:S.snapshot choices phase states st te):
 TE.vtyp 7679%num te=Fuint 1.
Proof.
 have A:=proj1 (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ RFJointEntry.m93366)).
 have B:=proj1 (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ RFJointEntry.m93368)).
 have D:=proj1 (S.nodes snap _ _ (ForwardNodes.ForwardNodes.find_member _ RFJointEntry.m93369)).
 cbn [LoFirrtl.type_of_fexpr] in A,B,D.
 rewrite (wire snap _ _ RFJointEntry.t7680) in A. change (TE.vtyp 8982%num te=Fuint 1) in A.
 rewrite A in B. change (TE.vtyp 8980%num te=Fuint 1) in B.
 rewrite B in D. exact D.
Qed.
Theorem previous {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1):
 is_zero (Store.acc 8924%num (lane_store v))=true ->
 is_zero (Store.acc 7680%num (lane_store w))=false ->
 is_zero (Store.acc 8856%num (lane_store v))=true /\
 is_zero (Store.acc 7680%num (lane_store v))=false.
Proof.
 move=> Idle. have Snap:=PCPortRegisters.PCPortRegisters.snap v.
 have Hold:=carry w Entry _ (view_root v).
 rewrite (next v Entry) /body /ref value_mux !value_ref value_literal in Hold.
 cbn [LoFirrtl.type_of_fexpr reg width lane_store] in Hold.
 rewrite (width7679 Snap) in Hold.
 unfold lane_store. rewrite Hold. case:(is_zero (Store.acc 1297%num _));last discriminate.
 move=> Ready. apply (RFJointEntry.stay Snap Idle).
 change (is_zero (C.fit (Fuint 1) (zext 0 (Store.acc 7679%num (lane_store v))))=false) in Ready.
 rewrite zext0 in Ready. exact (EventPortCommit.EventPortCommit.unfit _ _ Ready).
Qed.
Print Assumptions previous.
End RFJointEntryHistory.
