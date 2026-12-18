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
From NutFixed Require Import CSRPortIFUControlTypes CSRPortIFURequest CSRPortPCFIFO.
Module CSRPortIFUControl.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m87094:check_node dictionary lo_module_0_stmt_9464.
Proof. vm_compute;reflexivity. Qed.
Lemma m87122:check_node dictionary lo_module_0_stmt_9463.
Proof. vm_compute;reflexivity. Qed.
Lemma m5802:check_node dictionary lo_module_0_stmt_96667.
Proof. vm_compute;reflexivity. Qed.
Lemma m5860:check_node dictionary lo_module_0_stmt_96650.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortPCFIFO.CSRPortPCFIFO.
Definition issued x:=(if is_zero (Store.acc 5851%num x) then lsb (Store.acc 5858%num x)
 else lsb (Store.acc 187%num x)) && lsb (Store.acc 204%num x).
Lemma p81808:chain S.table S.base regs 1 81808%num 5802%num [::15827;102310;96727].
Proof. vm_compute;reflexivity. Qed.
Lemma p204:chain S.table S.base regs 1 204%num 81934%num [::102774;15701].
Proof. vm_compute;reflexivity. Qed.
Lemma p188:chain S.table S.base regs 1 188%num 187%num [::102782].
Proof. vm_compute;reflexivity. Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUControlTypes.CSRPortIFUControlTypes.widths snap).
Lemma redirected:Store.acc 81799%num x=[::clear x].
Proof.
 rewrite /clear /lane_store (path_value snap _ _ _ _ CSRPortPCFlush.CSRPortPCFlush.redirect)
  (path_value snap _ _ _ _ RFJointFlushLine.p81799) IBF91Cone.fit_one.
 by case:(lsb _).
Qed.
Lemma fire:Store.acc 87122%num x=[::issued x].
Proof.
 have B87122:=IBF91Cone.band_value _ _ _ _ 87122%num 81808%num 81934%num
    (wt 81808%num 1 ltac:(vm_compute;reflexivity))
    (wt 81934%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m87122)).
 have [_ V5802]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5802)) Logic.eq_refl.
 have L0:=wt 188%num 1 ltac:(vm_compute;reflexivity).
 have R0:=wt 5858%num 1 ltac:(vm_compute;reflexivity).
 rewrite (CSRPortIFURequest.CSRPortIFURequest.switch _ _ _ _ _ L0 R0) in V5802.
 cbn [L.type_of_fexpr] in V5802. rewrite L0 R0 maxnn IBF91Cone.fit_one in V5802.
 rewrite /issued /lane_store (proj2 B87122) (path_value snap _ _ _ _ p81808)
   V5802 (path_value snap _ _ _ _ p188) (path_value snap _ _ _ _ p204) !IBF91Cone.fit_one.
 by case:(is_zero _).
Qed.
Lemma advance:Store.acc 87094%num x=[::clear x || issued x].
Proof.
 have [_ V87094]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87094)) Logic.eq_refl.
 rewrite value_binary !value_ref in V87094. cbn [L.type_of_fexpr] in V87094.
 rewrite (wt 81799%num 1 ltac:(vm_compute;reflexivity)) (wt 87122%num 1 ltac:(vm_compute;reflexivity)) in V87094.
 have Red:=redirected. have Pulse:=fire.
 unfold lane_store in Red,Pulse. rewrite Red Pulse in V87094.
 rewrite /lane_store V87094. by case:(clear _);case:(issued _).
Qed.
Lemma relay: is_zero (Store.acc 5860%num x)=false ->
 is_zero (Store.acc 5851%num x)=true ->issued x=true.
Proof.
 have B5860:=IBF91Cone.band_value _ _ _ _ 5860%num 204%num 5858%num
    (wt 204%num 1 ltac:(vm_compute;reflexivity))
    (wt 5858%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5860)).
 rewrite /issued /lane_store (proj2 B5860). move=> Hit ->.
 rewrite andbC. move:Hit. by case:(_ && _).
Qed.
End Edge.
Print Assumptions advance.
Print Assumptions relay.
End CSRPortIFUControl.
