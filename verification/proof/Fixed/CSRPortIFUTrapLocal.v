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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUCSRTypes CSRPortIFUFlags CSRPortIFUBlocked CSRPortData CSRPortSystemActive CSRPortReturnActive.
Module CSRPortIFUTrapLocal.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m78525:check_node dictionary lo_module_0_stmt_20759.
Proof. vm_compute;reflexivity. Qed.
Lemma m78528:check_node dictionary lo_module_0_stmt_20757.
Proof. vm_compute;reflexivity. Qed.
Import CSRPortIFUFlags.CSRPortIFUFlags CSRPortData.CSRPortData.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUCSRTypes.CSRPortIFUCSRTypes.widths snap).
Lemma masked : is_zero (Store.acc 76041%num x)=true -> active x 78525%num=false.
Proof.
 move=> Off.
 have B78525:=IBF91Cone.band_value _ _ _ _ 78525%num 78528%num 78527%num
    (wt 78528%num 1 ltac:(vm_compute;reflexivity))
    (wt 78527%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78525)).
 have B78528:=IBF91Cone.band_value _ _ _ _ 78528%num 78530%num 78529%num
    (wt 78530%num 1 ltac:(vm_compute;reflexivity))
    (wt 78529%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m78528)).
 have A:hit x 76041%num=false:=CSRPortIFUBlocked.CSRPortIFUBlocked.no_bit _ Off.
 have B:hit x 79257%num=false by rewrite /hit (g79257 v) A.
 have D:hit x 79255%num=false by rewrite /hit (g79255 v) B.
 have E:hit x 78529%num=false by rewrite /hit (g78529 v) D.
 have Y:Store.acc 78528%num x=[::hit x 78530%num && hit x 78529%num]:=proj2 B78528.
 have Z:Store.acc 78525%num x=[::hit x 78528%num && hit x 78527%num]:=proj2 B78525.
 by rewrite /active Z /hit Y E andbF.
Qed.
Lemma quiet : is_zero (Store.acc 76041%num x)=true ->
 active x 78525%num=false /\ active x 78526%num=false /\ active x 78516%num=false /\
 active x 78517%num=false /\ active x 78518%num=false.
Proof.
 move=> Off. split;first exact (masked Off).
 apply (CSRPortSystemActive.CSRPortSystemActive.quiet snap).
 by rewrite /CSRPortReturnActive.CSRPortReturnActive.ready /active Off.
Qed.
End Edge.
Print Assumptions quiet.
End CSRPortIFUTrapLocal.
