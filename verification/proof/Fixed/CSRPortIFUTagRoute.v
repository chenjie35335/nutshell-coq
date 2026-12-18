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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTags CSRPortIFUTagTypes CSRPortIFUCacheAccepted.
From NutFixed Require Import CSRPortIFUTagStep CSRPortPCFetchResponse.
Module CSRPortIFUTagRoute.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUTagStep.CSRPortIFUTagStep.
Lemma p144:chain S.table S.base regs 87 144%num 5791%num [::102806;96738].
Proof. vm_compute;reflexivity. Qed.
Lemma p5850:chain S.table S.base regs 87 5850%num 5697%num [::96462;96771].
Proof. vm_compute;reflexivity. Qed.
Lemma m5791:check_node dictionary lo_module_0_stmt_96673.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUTagTypes.CSRPortIFUTagTypes.widths snap).
Theorem route:
 Store.acc 144%num x=C.fit (Fuint 87)
  (if is_zero (Store.acc 5851%num x) then Store.acc 5697%num x else Store.acc 192%num x).
Proof.
 have [_ M]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5791)) Logic.eq_refl.
 have L0:=wt 192%num 87 ltac:(vm_compute;reflexivity).
 have R0:=wt 5850%num 87 ltac:(vm_compute;reflexivity).
 rewrite (choice _ _ _ _ _ L0 R0) value_ref in M.
 cbn [L.type_of_fexpr] in M. rewrite L0 R0 maxnn in M.
 rewrite /lane_store (path_value snap _ _ _ _ p144) M fitted_twice (path_value snap _ _ _ _ p5850).
 by case:(is_zero _); rewrite ?fitted_twice.
Qed.
End Edge.
Print Assumptions route.
End CSRPortIFUTagRoute.
