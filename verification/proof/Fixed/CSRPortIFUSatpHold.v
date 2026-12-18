From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUSatpCell CSRPortIFUSatpTypes.
Module CSRPortIFUSatpHold.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m76669:check_node dictionary lo_module_0_stmt_19990.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUSatpCell.CSRPortIFUSatpCell.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUSatpTypes.CSRPortIFUSatpTypes.widths snap).
Theorem preserve:
 is_zero (Store.acc 76042%num x)=true ->is_zero (Store.acc 79235%num x)=true ->
 Store.acc 76565%num y=C.fit (Fuint 64) (Store.acc 76565%num x).
Proof.
 move=> Warm Hold.
 have Carry:=carry w Live _ (view_root v). rewrite (next v Live) /body /width value_mux !value_ref in Carry.
 cbn [reg L.type_of_fexpr] in Carry.
 rewrite (wt 76669%num 64 ltac:(vm_compute;reflexivity)) in Carry.
 have [_ V76669]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76669)) Logic.eq_refl.
 rewrite value_mux !value_ref in V76669. cbn [L.type_of_fexpr] in V76669.
 rewrite (wt 76565%num 64 ltac:(vm_compute;reflexivity)) (wt 79234%num 64 ltac:(vm_compute;reflexivity)) in V76669.
 unfold lane_store in Warm,Hold.
 rewrite Warm V76669 Hold in Carry.
 change (Store.acc 76565%num y=C.fit (Fuint 64) (zext 0 (C.fit (Fuint 64)
   (zext 0 (Store.acc 76565%num x))))) in Carry.
 by rewrite !zext0 fitted_twice in Carry.
Qed.
End Pair.
Print Assumptions preserve.
End CSRPortIFUSatpHold.
