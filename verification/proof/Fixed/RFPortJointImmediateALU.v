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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortShift RFPortCompare RFPortJointMultiply.
From NutFixed Require Import RFPortJointRegister RFPortJointRouted RFPortJointWide RFPortALUWord RFPortJointRegisterTags.
From NutFixed Require Import RFPortJointImmediateTags RFPortJointI.
Module RFJointImmediateALU.
Import RFJointImmediateTags.
Theorem accepts e u w x older out :
 List.In out outputs ->
 selected e u=Some out -> wrote (index e) w=true ->
 RFCommit.owner (x::older)=Some x ->
 Store.acc 8279%num w=from_nat 3 0 ->
 Store.acc 76115%num x=from_nat 7 (op out) ->
 Store.acc 30773%num u=Store.acc 76117%num x ->
 Store.acc 52564%num u=Store.acc 76116%num x ->
 C.fit (Fuint 64) (Store.acc 76117%num x)=Store.acc 76117%num x ->
 Store.acc 52564%num u=C.fit (Fuint 64) (Store.acc 74839%num u) ->
 RFJointWide.rules e u w (x::older).
Proof.
 move=> M Sel Hit Own FU Code Left Right Fit Alias.
 have Fitted:=RFJointRegister.fitted 0%num _ _ _ Left Fit.
 have Lower:low 64 (Store.acc 30773%num u)=Store.acc 76117%num x.
 { rewrite Left. by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Fit. }
 have Imm:C.fit (Fuint 64) (Store.acc 74839%num u)=Store.acc 76116%num x by rewrite -Alias.
 destruct M as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]].
 - right. exact (RFPaired.commit RFALUWord.output RFALUWord.tag RFALUWord.operands _ _ _ _ RFALUWord.SRAIW x Sel Hit Own FU Code (conj Left Right)).
 - right. exact (RFPaired.commit RFALUWord.output RFALUWord.tag RFALUWord.operands _ _ _ _ RFALUWord.SRLIW x Sel Hit Own FU Code (conj Left Right)).
 - right. exact (RFPaired.commit RFALUWord.output RFALUWord.tag RFALUWord.operands _ _ _ _ RFALUWord.SLLIW x Sel Hit Own FU Code (conj Left Right)).
 - right. exact (RFPaired.commit RFALUWord.output RFALUWord.tag RFALUWord.operands _ _ _ _ RFALUWord.ADDIW x Sel Hit Own FU Code (conj Left Right)).
 - left. do 9 left. right. exact (RFPaired.commit RFShift.output RFShift.tag RFShift.operands _ _ _ _ RFShift.SRAI x Sel Hit Own FU Code (conj Left Right)).
 - left. do 9 left. right. exact (RFPaired.commit RFShift.output RFShift.tag RFShift.operands _ _ _ _ RFShift.SRLI x Sel Hit Own FU Code (conj Left Right)).
 - left. do 9 left. right. exact (RFPaired.commit RFShift.output RFShift.tag RFShift.operands _ _ _ _ RFShift.SLLI x Sel Hit Own FU Code (conj Left Right)).
 - left. apply RFJointMultiply.inject.
   apply (RFJoint.alu _ _ _ _ (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 16) x ltac:(by do 16 right;left) Logic.eq_refl Sel Hit Own FU Code).
   + exact Fitted.
   + exact Imm.
 - left. apply RFJointMultiply.inject.
   apply (RFJoint.alu _ _ _ _ (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 17) x ltac:(by do 17 right;left) Logic.eq_refl Sel Hit Own FU Code).
   + exact Fitted.
   + exact Imm.
 - left. apply RFJointMultiply.inject.
   apply (RFJoint.alu _ _ _ _ (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 18) x ltac:(by do 18 right;left) Logic.eq_refl Sel Hit Own FU Code).
   + exact Fitted.
   + exact Imm.
 - left. do 8 left. right. exact (RFPaired.commit RFCompare.output RFCompare.tag RFCompare.operands _ _ _ _ RFCompare.SLTIU x Sel Hit Own FU Code (conj Lower Right)).
 - left. do 8 left. right. exact (RFPaired.commit RFCompare.output RFCompare.tag RFCompare.operands _ _ _ _ RFCompare.SLTI x Sel Hit Own FU Code (conj Lower Right)).
 - left. apply RFJointMultiply.inject.
   apply (RFJoint.alu _ _ _ _ (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 19) x ltac:(by do 19 right;left) Logic.eq_refl Sel Hit Own FU Code).
   + exact Fitted.
   + exact Imm.
Qed.
Print Assumptions accepts.
End RFJointImmediateALU.
