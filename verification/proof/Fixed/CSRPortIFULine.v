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
From NutProof Require ImmediatePayloadNodeSemantics.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot.
From NutFixed Require Import CSRPortIFUPacket CSRPortPCFetchResponse.
Module CSRPortIFULine.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows
 ActualFlatEdgeView ActualRegisterLane CSRPortIFUPacket.CSRPortIFUPacket CSRPortPCFetchResponse.CSRPortPCFetchResponse.
Definition line x:=(extract 38 0 (Store.acc 87051%num x),extract 38 0 (Store.acc 87044%num x)).
Lemma fields a b ix :size a=39 ->size b=39 ->
 (extract 38 0 (cat a (cat b ix)),extract 77 39 (cat a (cat b ix)))=(a,b).
Proof.
 move=> A B. rewrite extract39 (@low_size_cat _ _ _ A).
 have Width:size (cat a b)=78 by rewrite size_cat A B.
 change ((a,high 39 (low 78 (cat a (cat b ix))))=(a,b)).
 by rewrite catA (@low_size_cat _ _ _ Width) (@high_size_cat _ _ _ B).
Qed.
Theorem actual {choices phase previous sample states}
 (v:edge_view choices phase previous sample states):
 packet (Store.acc 192%num (lane_store v))=line (lane_store v).
Proof.
 unfold packet,user. rewrite extract82 fit_uint_low (low_low _ (Logic.eq_refl true:82<=87)) (actual_packet v).
 exact (fields _ _ _ (size_extract 38 0 _) (size_extract 38 0 _)).
Qed.
Lemma shrink word: packet (C.fit (Fuint 87) word)=packet word.
Proof. by rewrite /packet /user fitted_twice. Qed.
Print Assumptions actual.
End CSRPortIFULine.
