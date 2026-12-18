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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUJumpTypes CSRPortIFUFlags.
Module CSRPortIFUSatpVector.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m76943:check_node dictionary lo_module_0_stmt_20868.
Proof. vm_compute;reflexivity. Qed.
Lemma m78440:check_node dictionary lo_module_0_stmt_20867.
Proof. vm_compute;reflexivity. Qed.
Lemma m78441:check_node dictionary lo_module_0_stmt_20847.
Proof. vm_compute;reflexivity. Qed.
Lemma m78457:check_node dictionary lo_module_0_stmt_20846.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUJumpTypes.CSRPortIFUJumpTypes.widths snap).
Lemma satp :
 Store.acc 78898%num x=from_nat 12 384 ->
 Store.acc 78529%num x=[::true] ->
 Store.acc 78351%num x=[::true].
Proof.
 move=> Addr Wen.
 have [_ Q]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ CSRPortIFUFlags.CSRPortIFUFlags.m78938)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in Q. cbn [L.type_of_fexpr] in Q.
 unfold lane_store in Addr,Wen. rewrite (wt 78898%num 12 ltac:(vm_compute;reflexivity)) Addr in Q.
 by rewrite (CSRPortIFUFlags.CSRPortIFUFlags.g78351 v) /CSRPortIFUFlags.CSRPortIFUFlags.hit /lane_store Q Wen.
Qed.
Theorem priority : Store.acc 76943%num x=
 if ~~is_zero (Store.acc 78351%num x) then C.fit (Fuint 39) (Store.acc 78441%num x)
 else if ~~is_zero (Store.acc 77895%num x) then C.fit (Fuint 39) (Store.acc 78443%num x)
 else C.fit (Fuint 39) (Store.acc 78442%num x).
Proof.
 have [_ V76943]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76943)) Logic.eq_refl.
 have [_ V78440]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78440)) Logic.eq_refl.
 rewrite value_mux !value_ref in V76943. rewrite value_mux !value_ref in V78440.
 cbn [L.type_of_fexpr] in V76943,V78440.
 rewrite (wt 78441%num 39 ltac:(vm_compute;reflexivity)) (wt 78440%num 39 ltac:(vm_compute;reflexivity)) in V76943.
 rewrite (wt 78443%num 39 ltac:(vm_compute;reflexivity)) (wt 78442%num 39 ltac:(vm_compute;reflexivity)) in V78440.
 change (Store.acc 76943%num x=C.fit (Fuint 39) (if ~~is_zero (Store.acc 78351%num x)
    then zext 0 (Store.acc 78441%num x) else zext 0 (Store.acc 78440%num x))) in V76943.
 change (Store.acc 78440%num x=C.fit (Fuint 39) (if ~~is_zero (Store.acc 77895%num x)
    then zext 0 (Store.acc 78443%num x) else zext 0 (Store.acc 78442%num x))) in V78440.
 rewrite V76943 V78440 !zext0.
 case:(is_zero (Store.acc 78351%num x));last reflexivity.
 by case:(is_zero (Store.acc 77895%num x));rewrite fitted_twice.
Qed.
End Edge.
Print Assumptions priority.
End CSRPortIFUSatpVector.
