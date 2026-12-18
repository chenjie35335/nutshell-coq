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
From NutFixed Require Import CSRPortIFUFlagTypes .
Module CSRPortIFUVM.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m5869:check_node dictionary lo_module_0_stmt_96639.
Proof. vm_compute;reflexivity. Qed.
Lemma m5868:check_node dictionary lo_module_0_stmt_96640.
Proof. vm_compute;reflexivity. Qed.
Lemma m5867:check_node dictionary lo_module_0_stmt_96641.
Proof. vm_compute;reflexivity. Qed.
Lemma m5866:check_node dictionary lo_module_0_stmt_96642.
Proof. vm_compute;reflexivity. Qed.
Lemma m78452:check_node dictionary lo_module_0_stmt_20852.
Proof. vm_compute;reflexivity. Qed.
Lemma m5870:check_node dictionary lo_module_0_stmt_96635.
Proof. vm_compute;reflexivity. Qed.
Lemma m5744:check_node dictionary lo_module_0_stmt_96634.
Proof. vm_compute;reflexivity. Qed.
Lemma m66:check_node dictionary lo_module_0_stmt_101710.
Proof. vm_compute;reflexivity. Qed.
Lemma p1755:chain S.table S.base regs 64 1755%num 76565%num [::93911;23211;22573].
Proof. vm_compute;reflexivity. Qed.
Lemma p160:chain S.table S.base regs 64 160%num 66%num [::102796].
Proof. vm_compute;reflexivity. Qed.
Lemma t160:check_wire S.table S.base 160%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma t1755:check_wire S.table S.base 1755%num 64.
Proof. vm_compute;reflexivity. Qed.
Lemma p168:chain S.table S.base regs 2 168%num 76658%num [::102792;93901;23204;22566].
Proof. vm_compute;reflexivity. Qed.
Lemma p205:chain S.table S.base regs 1 205%num 2%num [::102773].
Proof. vm_compute;reflexivity. Qed.
Lemma p76042:chain S.table S.base regs 1 76042%num 2%num [::23538;94048;102334].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths snap).
Lemma reset: is_zero (Store.acc 205%num x)=true ->is_zero (Store.acc 76042%num x)=true.
Proof. by rewrite /lane_store (path_value snap _ _ _ _ p205) (path_value snap _ _ _ _ p76042). Qed.
Lemma mode:size (Store.acc 76658%num x)= 2 ->
 Store.acc 78452%num x=Store.acc 5866%num x.
Proof.
 have [_ V5866]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5866)) Logic.eq_refl.
 have [_ V78452]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78452)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in V5866. rewrite value_binary value_ref value_literal in V78452. cbn [L.type_of_fexpr] in V5866,V78452.
 rewrite (wt 168%num 2 ltac:(vm_compute;reflexivity)) (path_value snap _ _ _ _ p168) in V5866.
 rewrite (wt 76658%num 2 ltac:(vm_compute;reflexivity)) in V78452.
 rewrite /lane_store. move=> W. by rewrite V78452 V5866 (fit_at_width _ _ W).
Qed.
Lemma path_satp:Store.acc 5870%num x=C.fit (Fuint 64) (Store.acc 76565%num x).
Proof.
 have [_ V66]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m66)) Logic.eq_refl.
 have [T W]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5744)) Logic.eq_refl.
 have [_ L0]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5870)) Logic.eq_refl.
 rewrite value_ref in V66. rewrite value_ref in W. rewrite value_ref in L0. cbn [L.type_of_fexpr] in V66,T,W,L0.
 by rewrite /lane_store L0 T W (wire snap _ _ t160) (path_value snap _ _ _ _ p160) V66 (wire snap _ _ t1755)
   (path_value snap _ _ _ _ p1755) !fitted_twice.
Qed.
Lemma upper: Store.acc 5868%num x=
 C.fit (Fuint 4) (extract 63 60 (C.fit (Fuint 64) (Store.acc 76565%num x))).
Proof.
 have [_ [A _]]:=RFJointBits.raw snap 5869%num 5870%num 63 60 m5869.
 have [_ V5868]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m5868)) Logic.eq_refl.
 rewrite value_ref in V5868. cbn [L.type_of_fexpr] in V5868.
 rewrite (wt 5869%num 4 ltac:(vm_compute;reflexivity)) in V5868.
 have P:=path_satp. unfold lane_store in P. by rewrite /lane_store V5868 A P.
Qed.
End Edge.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma same_satp:Store.acc 76565%num y=C.fit (Fuint 64) (Store.acc 76565%num x) ->
 Store.acc 5867%num y=Store.acc 5867%num x.
Proof.
 move=> Eq. have A:=upper v. have B:=upper w. rewrite Eq fitted_twice in B.
 have sv:=ActualEdgeSnapshot.snap v. have sw:=ActualEdgeSnapshot.snap w.
 have [_ U]:=node_legacy _ _ _ _ _ _ _ (S.nodes sv _ _ (find_member _ m5867)) Logic.eq_refl.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes sw _ _ (find_member _ m5867)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in U. rewrite value_binary value_ref value_literal in V. cbn [L.type_of_fexpr] in U,V.
 unfold lane_store in A,B.
 rewrite (CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths sv 5868%num 4 ltac:(vm_compute;reflexivity)) A in U.
 rewrite (CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths sw 5868%num 4 ltac:(vm_compute;reflexivity)) B in V.
 exact (Logic.eq_trans V (Logic.eq_sym U)).
Qed.
Lemma priv:
 Store.acc 76658%num y=C.fit (Fuint 2) (Store.acc 76658%num x) \/ Store.acc 76658%num y=[::true;true] ->
 lsb (Store.acc 5866%num x)=false ->lsb (Store.acc 5866%num y)=false.
Proof.
 have sv:=ActualEdgeSnapshot.snap v. have sw:=ActualEdgeSnapshot.snap w.
 have [_ U]:=node_legacy _ _ _ _ _ _ _ (S.nodes sv _ _ (find_member _ m5866)) Logic.eq_refl.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes sw _ _ (find_member _ m5866)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in U. rewrite value_binary value_ref value_literal in V. cbn [L.type_of_fexpr] in U,V.
 rewrite (CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths sv 168%num 2 ltac:(vm_compute;reflexivity)) (path_value sv _ _ _ _ p168) in U.
 rewrite (CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths sw 168%num 2 ltac:(vm_compute;reflexivity)) (path_value sw _ _ _ _ p168) in V.
 rewrite /lane_store U V. move=> [->|->];first by rewrite fitted_twice.
 by [].
Qed.
End Pair.
Print Assumptions same_satp.
Print Assumptions priv.
End CSRPortIFUVM.
