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
From NutFixed Require Import CSRPortIFUSeqTypes CSRPortIFUPredictRoute.
Module CSRPortIFUSequenceTag.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m87102:check_node dictionary lo_module_0_stmt_9486.
Proof. vm_compute;reflexivity. Qed.
Lemma m87101:check_node dictionary lo_module_0_stmt_9487.
Proof. vm_compute;reflexivity. Qed.
Lemma m87100:check_node dictionary lo_module_0_stmt_9488.
Proof. vm_compute;reflexivity. Qed.
Lemma m87098:check_node dictionary lo_module_0_stmt_9489.
Proof. vm_compute;reflexivity. Qed.
Lemma m87097:check_node dictionary lo_module_0_stmt_9490.
Proof. vm_compute;reflexivity. Qed.
Lemma m87087:check_node dictionary lo_module_0_stmt_9491.
Proof. vm_compute;reflexivity. Qed.
Lemma m87086:check_node dictionary lo_module_0_stmt_9506.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Definition tagged q:=lsb (NBitsDef.extract 3 3 q).
Lemma flag a b:size a= 1 ->size b= 3 ->
 tagged (NBitsDef.extract 3 0 (C.fit (Fuint 4) (C.fit (Fuint 4) (b++a))))=lsb a.
Proof.
 case:a=>[|p [|z zs]];try discriminate. case:b=>[|r [|s [|t [|x xs]]]];try discriminate;reflexivity.
Qed.
Lemma pulse a:lsb (C.fit (Fuint 1) a)=lsb a.
Proof. by rewrite IBF91Cone.fit_one. Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUSeqTypes.CSRPortIFUSeqTypes.widths snap).
Theorem selected:
 tagged (NBitsDef.extract 3 0 (Store.acc 87086%num x))=true ->
 CSRPortIFUPredictRoute.CSRPortIFUPredictRoute.use_predict x=false.
Proof.
 have [_ V87102]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87102)) Logic.eq_refl.
 have [_ V87101]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87101)) Logic.eq_refl.
 have [_ V87100]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87100)) Logic.eq_refl.
 have [_ V87098]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87098)) Logic.eq_refl.
 have [_ V87097]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87097)) Logic.eq_refl.
 have [_ V87087]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87087)) Logic.eq_refl.
 have [_ V87086]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m87086)) Logic.eq_refl.
 rewrite value_mux ?value_ref !value_literal in V87102. cbn [L.type_of_fexpr] in V87102.
 rewrite ?zext0 in V87102.
 rewrite value_mux ?value_ref !value_literal in V87101. cbn [L.type_of_fexpr] in V87101.
 rewrite (wt 87102%num 1 ltac:(vm_compute;reflexivity)) in V87101.
 rewrite ?zext0 in V87101.
 rewrite value_mux ?value_ref !value_literal in V87100. cbn [L.type_of_fexpr] in V87100.
 rewrite (wt 87101%num 1 ltac:(vm_compute;reflexivity)) in V87100.
 rewrite ?zext0 in V87100.
 rewrite value_mux ?value_ref !value_literal in V87098. cbn [L.type_of_fexpr] in V87098.
 rewrite (wt 87100%num 1 ltac:(vm_compute;reflexivity)) in V87098.
 rewrite ?zext0 in V87098.
 have A:size (Store.acc 87098%num (C.current_values (view_state v)))= 1.
 { rewrite V87098 fit_uint_low size_low. reflexivity. }
 have B:size (Store.acc 87097%num (C.current_values (view_state v)))= 3.
 { rewrite V87097. cbn [L.type_of_fexpr].
   rewrite (wt 87099%num 3 ltac:(vm_compute;reflexivity)) fit_uint_low size_low. reflexivity. }
 rewrite value_binary !value_ref in V87087. cbn [L.type_of_fexpr] in V87087.
 rewrite (wt 87098%num 1 ltac:(vm_compute;reflexivity)) (wt 87097%num 3 ltac:(vm_compute;reflexivity)) in V87087.
 rewrite value_ref in V87086. cbn [L.type_of_fexpr] in V87086.
 rewrite (wt 87087%num 4 ltac:(vm_compute;reflexivity)) in V87086.
 unfold lane_store. rewrite V87086 V87087.
 change (tagged (NBitsDef.extract 3 0 (C.fit (Fuint 4) (C.fit (Fuint 4)
    (Store.acc 87097%num (C.current_values (view_state v))++Store.acc 87098%num (C.current_values (view_state v))))))=true ->CSRPortIFUPredictRoute.CSRPortIFUPredictRoute.use_predict (C.current_values (view_state v))=false).
 rewrite (flag _ _ A B) V87098 V87100 V87101 V87102 /CSRPortIFUPredictRoute.CSRPortIFUPredictRoute.use_predict.
 by case:(is_zero (Store.acc 81799%num _));case:(is_zero (Store.acc 87032%num _));
    case:(is_zero (Store.acc 87103%num _));case:(is_zero (Store.acc 87104%num _)).
Qed.
End Edge.
Print Assumptions selected.
End CSRPortIFUSequenceTag.
