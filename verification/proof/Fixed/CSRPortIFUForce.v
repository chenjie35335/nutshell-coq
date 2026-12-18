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
From NutFixed Require Import CSRPortIFUForceTypes .
Module CSRPortIFUForce.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Lemma m86885:check_node dictionary lo_module_0_stmt_9827.
Proof. vm_compute;reflexivity. Qed.
Lemma m86917:check_node dictionary lo_module_0_stmt_9824.
Proof. vm_compute;reflexivity. Qed.
Lemma m86919:check_node dictionary lo_module_0_stmt_9823.
Proof. vm_compute;reflexivity. Qed.
Lemma m86921:check_node dictionary lo_module_0_stmt_9822.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Lemma check y:size y= 3 ->
 C.fit (Fuint 1) (L.ebinop_op (Bcomp Beq) (Fuint 3) (Fuint 3) y [::false;false;true])=
 [::y==[::false;false;true]].
Proof. destruct y as [|a [|b [|c [|d tl]]]];try discriminate;by destruct a,b,c. Qed.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Local Notation snap:=(ActualEdgeSnapshot.snap v).
Local Notation wt:=(CSRPortIFUForceTypes.CSRPortIFUForceTypes.widths snap).
Theorem gate:lsb (Store.acc 86885%num x)=true ->
 NBitsDef.extract 2 0 (Store.acc 81779%num x)=[::false;false;true].
Proof.
 have [_ B86885]:=IBF91Cone.band_value _ _ _ _ 86885%num 86917%num 86916%num
    (wt 86917%num 1 ltac:(vm_compute;reflexivity))
    (wt 86916%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m86885)).
 have [_ B86917]:=IBF91Cone.band_value _ _ _ _ 86917%num 86920%num 86919%num
    (wt 86920%num 1 ltac:(vm_compute;reflexivity))
    (wt 86919%num 1 ltac:(vm_compute;reflexivity)) (S.nodes snap _ _ (find_member _ m86917)).
 have [_ V86919]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (find_member _ m86919)) Logic.eq_refl.
 have [T [A W]]:=RFJointBits.raw snap 86921%num 81779%num 2 0 m86921.
 rewrite value_binary value_ref value_literal in V86919. cbn [L.type_of_fexpr] in V86919.
 change (TE.vtyp 86921%num (view_types v)=Fuint 3) in T.
 rewrite T A (check _ W) in V86919.
 unfold lane_store. rewrite B86885 B86917 V86919.
 cbn [lsb head]. move=> /andP [/andP [_ /eqP E] _]. exact E.
Qed.
End Edge.
Print Assumptions gate.
End CSRPortIFUForce.
