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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUWalkCell CSRPortIFUWalkTypes.
Module CSRPortIFUWalkMux.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m76682:check_node dictionary lo_module_0_stmt_21495.
Proof. vm_compute;reflexivity. Qed.
Lemma m77893:check_node dictionary lo_module_0_stmt_21339.
Proof. vm_compute;reflexivity. Qed.
Lemma m78031:check_node dictionary lo_module_0_stmt_21215.
Proof. vm_compute;reflexivity. Qed.
Lemma m78132:check_node dictionary lo_module_0_stmt_21089.
Proof. vm_compute;reflexivity. Qed.
Lemma m78234:check_node dictionary lo_module_0_stmt_20169.
Proof. vm_compute;reflexivity. Qed.
Lemma m79103:check_node dictionary lo_module_0_stmt_20090.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUWalkCell.CSRPortIFUWalkCell.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUWalkTypes.CSRPortIFUWalkTypes.widths snap).
Theorem preserve:
 is_zero (Store.acc 76042%num x)=true ->is_zero (Store.acc 77895%num x)=true ->
 is_zero (Store.acc 78033%num x)=true ->is_zero (Store.acc 78131%num x)=true ->
 is_zero (Store.acc 78233%num x)=true ->is_zero (Store.acc 79105%num x)=true ->
 is_zero (Store.acc 79161%num x)=true ->
 Store.acc 76599%num y=C.fit (Fuint 64) (Store.acc 76599%num x).
Proof.
 move=> Warm Silent A B D E G.
 have Carry:=carry w Live _ (view_root v). rewrite (next v Live) /body /width value_mux !value_ref in Carry.
 cbn [reg L.type_of_fexpr] in Carry.
 rewrite (wt 76682%num 64 ltac:(vm_compute;reflexivity)) in Carry.
 unfold lane_store in Warm,Silent,A,B,D,E,G.
 rewrite Warm in Carry.
 have [_ V76682]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m76682)) Logic.eq_refl.
 rewrite value_mux !value_ref in V76682. cbn [L.type_of_fexpr] in V76682.
 rewrite (wt 77894%num 64 ltac:(vm_compute;reflexivity)) (wt 77893%num 64 ltac:(vm_compute;reflexivity)) Silent in V76682.
 change (Store.acc 76682%num x=C.fit (Fuint 64) (zext 0 (Store.acc 77893%num x))) in V76682.
 rewrite zext0 in V76682.
 have [_ V77893]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m77893)) Logic.eq_refl.
 rewrite value_mux !value_ref in V77893. cbn [L.type_of_fexpr] in V77893.
 rewrite (wt 78032%num 64 ltac:(vm_compute;reflexivity)) (wt 78031%num 64 ltac:(vm_compute;reflexivity)) A in V77893.
 change (Store.acc 77893%num x=C.fit (Fuint 64) (zext 0 (Store.acc 78031%num x))) in V77893.
 rewrite zext0 in V77893.
 have [_ V78031]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78031)) Logic.eq_refl.
 rewrite value_mux !value_ref in V78031. cbn [L.type_of_fexpr] in V78031.
 rewrite (wt 78133%num 64 ltac:(vm_compute;reflexivity)) (wt 78132%num 64 ltac:(vm_compute;reflexivity)) B in V78031.
 change (Store.acc 78031%num x=C.fit (Fuint 64) (zext 0 (Store.acc 78132%num x))) in V78031.
 rewrite zext0 in V78031.
 have [_ V78132]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78132)) Logic.eq_refl.
 rewrite value_mux !value_ref in V78132. cbn [L.type_of_fexpr] in V78132.
 rewrite (wt 78235%num 64 ltac:(vm_compute;reflexivity)) (wt 78234%num 64 ltac:(vm_compute;reflexivity)) D in V78132.
 change (Store.acc 78132%num x=C.fit (Fuint 64) (zext 0 (Store.acc 78234%num x))) in V78132.
 rewrite zext0 in V78132.
 have [_ V78234]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m78234)) Logic.eq_refl.
 rewrite value_mux !value_ref in V78234. cbn [L.type_of_fexpr] in V78234.
 rewrite (wt 79104%num 64 ltac:(vm_compute;reflexivity)) (wt 79103%num 64 ltac:(vm_compute;reflexivity)) E in V78234.
 change (Store.acc 78234%num x=C.fit (Fuint 64) (zext 0 (Store.acc 79103%num x))) in V78234.
 rewrite zext0 in V78234.
 have [_ V79103]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m79103)) Logic.eq_refl.
 rewrite value_mux !value_ref in V79103. cbn [L.type_of_fexpr] in V79103.
 rewrite (wt 79160%num 64 ltac:(vm_compute;reflexivity)) (wt 76599%num 64 ltac:(vm_compute;reflexivity)) G in V79103.
 change (Store.acc 79103%num x=C.fit (Fuint 64) (zext 0 (Store.acc 76599%num x))) in V79103.
 rewrite zext0 in V79103.
 change (Store.acc 76599%num y=C.fit (Fuint 64) (zext 0 (Store.acc 76682%num x))) in Carry.
 by rewrite zext0 V76682 V77893 V78031 V78132 V78234 V79103 !fitted_twice in Carry.
Qed.
End Pair.
Print Assumptions preserve.
End CSRPortIFUWalkMux.
