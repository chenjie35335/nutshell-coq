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
From NutFixed Require Import RFPortJointReadSource RFPortJointReadMask RFPortJointReadRows
 RFPortLoadReference RFPortJointWBMatch RFPortLoadHistoryPattern.
Module RFJointLoadPattern.
Import RFJointReadMask.
Lemma correspondence op :
 RFLoadPattern.mask_for op=zext 32 (padded (RFJointReadRows.pattern_bits op)) /\
 RFLoadPattern.code op=zext 32 (padded (RFJointReadRows.literal op)).
Proof. destruct op;vm_compute;split;reflexivity. Qed.
Lemma selected_word {choices phase states st te} (snap:S.snapshot choices phase states st te) e op b:
 let s:=C.current_values st in
 selected e s=Some (ReferenceLoads.output op) ->
 Store.acc 19145%num s=low 32 b -> RFLoadPattern.pattern op b.
Proof.
 move=> s E Word. have [_ [Gate _]]:=RFJointReadSource.source _ _ _ E.
 have Match:=from_gate snap op Gate. rewrite Word in Match.
 have [M T]:=correspondence op.
 rewrite /RFLoadPattern.pattern M T.
 exact (RFJointWBMatch.lift _ _ _ (width op) (eqP Match)).
Qed.
Print Assumptions selected_word.
End RFJointLoadPattern.
