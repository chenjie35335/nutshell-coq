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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUBranchTypes.
Module CSRPortIFUBranchCompare.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m81001:check_node dictionary lo_module_0_stmt_17541.
Proof. vm_compute;reflexivity. Qed.
Lemma m80782:check_node dictionary lo_module_0_stmt_17575.
Proof. vm_compute;reflexivity. Qed.
Lemma p76480:chain S.table S.base regs 39 76480%num 80782%num [::17803].
Proof. vm_compute;reflexivity. Qed.
Lemma p76111:chain S.table S.base regs 39 76111%num 8406%num [::23473].
Proof. vm_compute;reflexivity. Qed.
Lemma p8406:chain S.table S.base regs 39 8406%num 7674%num [::94052].
Proof. vm_compute;reflexivity. Qed.
Lemma p76460:chain S.table S.base regs 1 76460%num 80781%num [::17805].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Lemma compare39 (a b:bits) :
 C.fit (Fuint 1) (L.ebinop_op (Bcomp Bneq) (Fuint 39) (Fuint 39) (C.fit (Fuint 39) a) (C.fit (Fuint 39) b)) =
 [::C.fit (Fuint 39) a != C.fit (Fuint 39) b].
Proof.
 rewrite !fit_uint_low.
 change (low 1 [::~~(zext (maxn (size (low 39 a)) (size (low 39 b)) - size (low 39 a)) (low 39 a) ==
   zext (maxn (size (low 39 a)) (size (low 39 b)) - size (low 39 b)) (low 39 b))]=[::low 39 a != low 39 b]).
 rewrite !size_low maxnn subnn !zext0. by case:(low 39 a == low 39 b).
Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUBranchTypes.CSRPortIFUBranchTypes.widths snap).
Theorem compare :
 Store.acc 81001%num x=[::C.fit (Fuint 39) (Store.acc 80782%num x) != Store.acc 8406%num x].
Proof.
 have [_ V81001]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m81001)) Logic.eq_refl.
 rewrite value_binary !value_ref in V81001. cbn [L.type_of_fexpr] in V81001.
 rewrite (wt 76480%num 39 ltac:(vm_compute;reflexivity)) (wt 76111%num 39 ltac:(vm_compute;reflexivity)) in V81001.
 by rewrite /lane_store V81001 (path_value snap _ _ _ _ p76480) (path_value snap _ _ _ _ p76111)
  compare39 (path_value snap _ _ _ _ p8406) fit_idempotent.
Qed.
Theorem address :
 Store.acc 80782%num x=C.fit (Fuint 39)
  (if ~~is_zero (Store.acc 80973%num x) then Store.acc 80972%num x else Store.acc 80789%num x).
Proof.
 have [_ V80782]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m80782)) Logic.eq_refl.
 rewrite value_mux !value_ref in V80782. cbn [L.type_of_fexpr] in V80782.
 rewrite (wt 80972%num 39 ltac:(vm_compute;reflexivity)) (wt 80789%num 39 ltac:(vm_compute;reflexivity)) in V80782.
 change (Store.acc 80782%num x=C.fit (Fuint 39) (if ~~is_zero (Store.acc 80973%num x)
    then zext 0 (Store.acc 80972%num x) else zext 0 (Store.acc 80789%num x))) in V80782.
 by rewrite V80782 !zext0.
Qed.
End Edge.
Print Assumptions compare.
Print Assumptions address.
End CSRPortIFUBranchCompare.
