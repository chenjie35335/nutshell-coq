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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUInvalidTypes CSRPortDecoderOverride CSRPortEventQueueRead CSRPortEventPacket.
Module CSRPortIFUTrapInvalid.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m85431:check_node dictionary lo_module_0_stmt_11672.
Proof. vm_compute;reflexivity. Qed.
Lemma m85429:check_node dictionary lo_module_0_stmt_11674.
Proof. vm_compute;reflexivity. Qed.
Lemma m85392:check_node dictionary lo_module_0_stmt_11675.
Proof. vm_compute;reflexivity. Qed.
Lemma m84046:check_node dictionary lo_module_0_stmt_13219.
Proof. vm_compute;reflexivity. Qed.
Lemma m84044:check_node dictionary lo_module_0_stmt_13221.
Proof. vm_compute;reflexivity. Qed.
Lemma m84006:check_node dictionary lo_module_0_stmt_13222.
Proof. vm_compute;reflexivity. Qed.
Lemma m85433:check_node dictionary lo_module_0_stmt_10955.
Proof. vm_compute;reflexivity. Qed.
Lemma m84048:check_node dictionary lo_module_0_stmt_12502.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Section Edge.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation x:=(C.current_values state).
Local Notation wt:=(CSRPortIFUInvalidTypes.CSRPortIFUInvalidTypes.widths snap).
Import CSRPortEventQueueRead.CSRPortEventQueueRead CSRPortEventPacket.CSRPortEventPacket.
Lemma valid85433:Store.acc 85433%num x<>zeros 4 -> Store.acc 85392%num x=[::false].
Proof.
 move=> H.
 have [_ V85431]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m85431)) Logic.eq_refl.
 have B85429:=IBF91Cone.band_value _ _ _ _ 85429%num 85431%num 85430%num
    (wt 85431%num 1 ltac:(vm_compute;reflexivity))
    (wt 85430%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m85429)).
 have B85392:=IBF91Cone.band_value _ _ _ _ 85392%num 85429%num 83859%num
    (wt 85429%num 1 ltac:(vm_compute;reflexivity))
    (wt 83859%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m85392)).
 rewrite value_binary value_ref value_literal in V85431. cbn [L.type_of_fexpr] in V85431.
 rewrite (wt 85433%num 4 ltac:(vm_compute;reflexivity)) in V85431.
 have [Ty [word [_ Raw]]]:=S.nodes snap _ _ (find_member _ m85433).
 have Len:size (Store.acc 85433%num x)=4 by rewrite Raw -Ty (wt 85433%num 4 ltac:(vm_compute;reflexivity)) fit_uint_low size_low.
 set a:=Store.acc 85433%num x. set b:=[::false].
 change (Store.acc 85431%num x=C.fit (Fuint 1)
 [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b]) in V85431.
 unfold a in V85431. rewrite Len in V85431.
 change (Store.acc 85431%num x=C.fit (Fuint 1) [::zext 0 (Store.acc 85433%num x)==zeros 4]) in V85431.
 have K:Store.acc 85433%num x != zeros 4 by apply/negP=> /eqP E;exact (H E).
 rewrite zext0 (negbTE K) in V85431.
 by rewrite (proj2 B85392) (proj2 B85429) V85431.
Qed.
Lemma valid84048:Store.acc 84048%num x<>zeros 4 -> Store.acc 84006%num x=[::false].
Proof.
 move=> H.
 have [_ V84046]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m84046)) Logic.eq_refl.
 have B84044:=IBF91Cone.band_value _ _ _ _ 84044%num 84046%num 84045%num
    (wt 84046%num 1 ltac:(vm_compute;reflexivity))
    (wt 84045%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m84044)).
 have B84006:=IBF91Cone.band_value _ _ _ _ 84006%num 84044%num 83814%num
    (wt 84044%num 1 ltac:(vm_compute;reflexivity))
    (wt 83814%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m84006)).
 rewrite value_binary value_ref value_literal in V84046. cbn [L.type_of_fexpr] in V84046.
 rewrite (wt 84048%num 4 ltac:(vm_compute;reflexivity)) in V84046.
 have [Ty [word [_ Raw]]]:=S.nodes snap _ _ (find_member _ m84048).
 have Len:size (Store.acc 84048%num x)=4 by rewrite Raw -Ty (wt 84048%num 4 ltac:(vm_compute;reflexivity)) fit_uint_low size_low.
 set a:=Store.acc 84048%num x. set b:=[::false].
 change (Store.acc 84046%num x=C.fit (Fuint 1)
 [::zext (maxn (size a) (size b)-size a) a == zext (maxn (size a) (size b)-size b) b]) in V84046.
 unfold a in V84046. rewrite Len in V84046.
 change (Store.acc 84046%num x=C.fit (Fuint 1) [::zext 0 (Store.acc 84048%num x)==zeros 4]) in V84046.
 have K:Store.acc 84048%num x != zeros 4 by apply/negP=> /eqP E;exact (H E).
 rewrite zext0 (negbTE K) in V84046.
 by rewrite (proj2 B84006) (proj2 B84044) V84046.
Qed.
Theorem accepted p: Store.acc (CSRPortDecoderOverride.CSRPortDecoderOverride.kind p) x<>zeros 4 ->
 value Flag25 (Some (x,p))=false.
Proof.
 destruct p.
 - move=> U. change (~~is_zero (C.fit (Fuint 1) (Store.acc 85392%num x))=false).
   by rewrite (valid85433 U).
 - move=> U. change (~~is_zero (C.fit (Fuint 1) (Store.acc 84006%num x))=false).
   by rewrite (valid84048 U).
Qed.
End Edge.
Print Assumptions accepted.
End CSRPortIFUTrapInvalid.
