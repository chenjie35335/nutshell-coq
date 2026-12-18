From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortCSRDUT RFPortCSRBinding RFPortCSRVisible.
From NutFixed Require Import RFPortJointCSRDUT RFPortJointCSR RFPortJointCSRRead RFPortJointCSRPrefix
 FixedCSRReadResult FixedCSRPrefixWires FixedCSRXLen CSRPortOldBank.
Module RFJointProjection.
Import CSRVisible.
Lemma bits a b:exposes a=exposes b -> coherent a b.
Proof.
 move=> E i Lt. have H:=f_equal (fun x=>bit x i) E.
 change (bit (exposes a) i=bit (exposes b) i) in H.
 rewrite (exposed _ _ Lt) (exposed _ _ Lt) in H.
 split;[move=> A B|split;move=> A B];by rewrite A B ?andbT ?andbF in H.
Qed.
Lemma read x a:
 exposes (RFJointCSRDUT.dut_source a x)=CSRPortOldBank.CSRPortOldBank.old x a.
Proof.
 rewrite /RFJointCSRDUT.dut_source /CSRPortOldBank.CSRPortOldBank.old.
 case:(CSRDUT.lookup _ _)=> [r|]; last reflexivity.
 change (low 64 (CSRDUT.portion x r)=CSRDUT.projection x r).
 have Le:size(CSRDUT.portion x r)<=64 by rewrite /CSRDUT.portion size_low /CSRDUT.pw; case: (_ == _).
 by rewrite (low_oversize Le) /CSRDUT.projection /zext /CSRDUT.portion size_low.
Qed.
Lemma visible y:RFJointCSRPrefix.special y=false ->
 exposes (RFJointCSRRead.from_bank y)=FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y).
Proof.
 move=> Ordinary. rewrite /RFJointCSRRead.from_bank Ordinary /exposes /FixedCSRReadResult.FixedCSRReadResult.visible.
 cbn [old mask span]. by rewrite RFJointCSRRead.band FixedCSRPrefixWires.FixedCSRPrefixWires.twice.
Qed.
(* Internal transfer only. The per-address proofs instantiate the bank
   computation with prior physical registers and real bit masks. *)
Lemma source x y:
 Store.acc 19671%num y=Store.acc 78898%num x ->
 FixedCSRXLen.FixedCSRXLen.rv64 y ->
 FixedCSRReadResult.FixedCSRReadResult.implemented (Store.acc 19671%num y) ->
 RFJointCSRPrefix.special y=false ->
 CSRPortOldBank.CSRPortOldBank.old x (Store.acc 19671%num y)=
 FixedCSRReadResult.FixedCSRReadResult.visible y (Store.acc 19671%num y) ->
 RFJointCSR.sources y x.
Proof.
 move=> Address XL Implemented Ordinary Eq.
 split;first exact Address. split;first exact XL. split;first exact Implemented.
 apply bits. by rewrite (visible _ Ordinary) read Eq.
Qed.
Print Assumptions source.
End RFJointProjection.
