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
From NutFixed Require Import CSRPortIFUValidBeat.
Module CSRPortIFURequest.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m5630:check_node dictionary lo_module_0_stmt_96956.
Proof. vm_compute;reflexivity. Qed.
Lemma m5797:check_node dictionary lo_module_0_stmt_96677.
Proof. vm_compute;reflexivity. Qed.
Lemma m5846:check_node dictionary lo_module_0_stmt_96666.
Proof. vm_compute;reflexivity. Qed.
Lemma m6026:check_node dictionary lo_module_0_stmt_95950.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUValidBeat.CSRPortIFUValidBeat.
Lemma p156:chain S.table S.base regs 1 156%num 5797%num [::102800;96732].
Proof. vm_compute;reflexivity. Qed.
Lemma p5859:chain S.table S.base regs 1 5859%num 6026%num [::96456].
Proof. vm_compute;reflexivity. Qed.
Lemma p5765:chain S.table S.base regs 1 5765%num 5709%num [::96765].
Proof. vm_compute;reflexivity. Qed.
Lemma switch te store c l r:TE.vtyp l te=Fuint 1 -> TE.vtyp r te=Fuint 1 ->
 C.value (@Emux VarOrder.T (@Eref VarOrder.T c) (@Eref VarOrder.T l) (@Eref VarOrder.T r)) store te=
 if is_zero (Store.acc c store) then Store.acc r store else Store.acc l store.
Proof.
 move=> A B. rewrite value_mux !value_ref. cbn [L.type_of_fexpr]. rewrite A B.
 change ((if ~~is_zero (Store.acc c store) then zext 0 (Store.acc l store) else zext 0 (Store.acc r store))=
 if is_zero (Store.acc c store) then Store.acc r store else Store.acc l store).
 rewrite !zext0. by case:(is_zero _).
Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUReadyTypes.CSRPortIFUReadyTypes.widths snap).
Theorem accepted:
 is_zero (Store.acc 5630%num x)=false ->
 lsb (Store.acc 187%num x)=true /\
 (if is_zero (Store.acc 5851%num x) then lsb (Store.acc 5709%num x) else lsb (Store.acc 204%num x))=true.
Proof.
 have B5630:=IBF91Cone.band_value _ _ _ _ 5630%num 187%num 156%num
    (wt 187%num 1 ltac:(vm_compute;reflexivity))
    (wt 156%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m5630)).
 have B6026:=IBF91Cone.band_value _ _ _ _ 6026%num 5765%num 6654%num
    (wt 5765%num 1 ltac:(vm_compute;reflexivity))
    (wt 6654%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m6026)).
 have [_ V5797]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5797)) Logic.eq_refl.
 rewrite (const_mux _ _ _ _ _ (wt 5846%num 1 ltac:(vm_compute;reflexivity))) in V5797.
 cbn [L.type_of_fexpr] in V5797. rewrite (wt 5846%num 1 ltac:(vm_compute;reflexivity)) maxnn IBF91Cone.fit_one in V5797.
 have [_ V5846]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5846)) Logic.eq_refl.
 have L0:=wt 204%num 1 ltac:(vm_compute;reflexivity).
 have R0:=wt 5859%num 1 ltac:(vm_compute;reflexivity).
 rewrite (switch _ _ _ _ _ L0 R0) in V5846.
 cbn [L.type_of_fexpr] in V5846. rewrite L0 R0 maxnn IBF91Cone.fit_one in V5846.
 rewrite /lane_store (proj2 B5630) (path_value snap _ _ _ _ p156) V5797 V5846
  (path_value snap _ _ _ _ p5859) (proj2 B6026) (path_value snap _ _ _ _ p5765)
  !IBF91Cone.fit_one.
 case:(lsb (Store.acc 187%num _));last discriminate.
 case:(is_zero (Store.acc 5847%num _));last discriminate.
 case:(is_zero (Store.acc 5851%num _)).
 - case:(lsb (Store.acc 5709%num _));first by split.
   discriminate.
 - case:(lsb (Store.acc 204%num _));first by split.
   discriminate.
Qed.
End Edge.
Print Assumptions accepted.
End CSRPortIFURequest.
