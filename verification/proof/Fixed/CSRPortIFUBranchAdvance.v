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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchSteps CSRPortPCIBFForecast CSRPortPCIBFPorts.
Module CSRPortIFUBranchAdvance.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m80977:check_node dictionary lo_module_0_stmt_17570.
Proof. vm_compute;reflexivity. Qed.
Lemma m80976:check_node dictionary lo_module_0_stmt_17572.
Proof. vm_compute;reflexivity. Qed.
Lemma m80975:check_node dictionary lo_module_0_stmt_17571.
Proof. vm_compute;reflexivity. Qed.
Lemma m80974:check_node dictionary lo_module_0_stmt_17573.
Proof. vm_compute;reflexivity. Qed.
Lemma m80972:check_node dictionary lo_module_0_stmt_17574.
Proof. vm_compute;reflexivity. Qed.
Lemma m80997:check_node dictionary lo_module_0_stmt_17544.
Proof. vm_compute;reflexivity. Qed.
Lemma m80785:check_node dictionary lo_module_0_stmt_17545.
Proof. vm_compute;reflexivity. Qed.
Lemma p76112:chain S.table S.base regs 39 76112%num 8407%num [::23472].
Proof. vm_compute;reflexivity. Qed.
Lemma p76113:chain S.table S.base regs 64 76113%num 8408%num [::23471].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortPCIBFForecast.CSRPortPCIBFForecast CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Definition small (s:Store.t):=extract 1 0 (C.fit (Fuint 64) (Store.acc 8408%num s)) != [::true;true].
Definition sequential (s:Store.t):=put (inc (put (Store.acc 8407%num s)) (if small s then 2 else 4)).
Lemma different a : size a= 2 ->
 C.fit (Fuint 1) (L.ebinop_op (Bcomp Bneq) (Fuint 2) (Fuint 2) a [::true;true])=[::a != [::true;true]].
Proof. destruct a as [|b [|c [|d t]]];try discriminate;by destruct b,c. Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUBranchSteps.CSRPortIFUBranchSteps.widths snap).
Theorem compressed:Store.acc 80785%num x=[::small x].
Proof.
 have [_ [A W]]:=RFJointBits.raw snap 80997%num 76113%num 1 0 m80997.
 have [_ V80785]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80785)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V80785. cbn [L.type_of_fexpr] in V80785.
 rewrite (wt 80997%num 2 ltac:(vm_compute;reflexivity)) in V80785.
 rewrite /lane_store /small V80785 A (different _ W) (path_value snap _ _ _ _ p76113). reflexivity.
Qed.
Theorem advance:Store.acc 80972%num x=sequential x.
Proof.
 have W:=wt 76112%num 39 ltac:(vm_compute;reflexivity).
 have [_ A]:=add2 snap 80977%num 76112%num 80975%num m80977 m80975 W.
 have [_ B]:=add4 snap 80976%num 76112%num 80974%num m80976 m80974 W.
 have [_ V80972]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80972)) Logic.eq_refl.
 rewrite value_mux !value_ref in V80972. cbn [L.type_of_fexpr] in V80972.
 rewrite (wt 80975%num 39 ltac:(vm_compute;reflexivity)) (wt 80974%num 39 ltac:(vm_compute;reflexivity)) in V80972.
 change (Store.acc 80972%num x=C.fit (Fuint 39) (if ~~is_zero (Store.acc 80785%num x)
    then zext 0 (Store.acc 80975%num x) else zext 0 (Store.acc 80974%num x))) in V80972.
 rewrite V80972 !zext0 compressed /sequential /lane_store A B (path_value snap _ _ _ _ p76112) /put.
 by case:(small (C.current_values (view_state v)));rewrite !fit_idempotent.
Qed.
End Edge.
Print Assumptions advance.
End CSRPortIFUBranchAdvance.
