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
Module RFJointRegisterALU.
Import RFJointRegisterTags.
Definition standard:seq VarOrder.T:=[::57825%num;57950%num;58074%num;58198%num;58323%num;60018%num;60135%num;60252%num;60372%num;60490%num;60607%num;60725%num;60845%num;60963%num;61080%num].
Definition direct b:=RFJointWide.Regular (RFJointRouted.Direct b).
Lemma witness out:List.In out standard ->
 fu out=0 /\
 (RFJointRegister.operation out (op out) \/
 RFJointWide.operation out (op out) (direct false) (direct true)).
Proof.
 unfold standard. move=> [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]];split;try reflexivity.
 - right. exact (RFJointWide.word RFALUWord.SRAW (direct false) (direct true) Logic.eq_refl Logic.eq_refl).
 - right. exact (RFJointWide.word RFALUWord.SRLW (direct false) (direct true) Logic.eq_refl Logic.eq_refl).
 - right. exact (RFJointWide.word RFALUWord.SLLW (direct false) (direct true) Logic.eq_refl Logic.eq_refl).
 - right. exact (RFJointWide.word RFALUWord.SUBW (direct false) (direct true) Logic.eq_refl Logic.eq_refl).
 - right. exact (RFJointWide.word RFALUWord.ADDW (direct false) (direct true) Logic.eq_refl Logic.eq_refl).
 - left. apply (RFJointRegister.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 11));try reflexivity.
   do 11 right. by left.
 - left. apply (RFJointRegister.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 12));try reflexivity.
   do 12 right. by left.
 - left. exact (RFJointRegister.sh RFShift.SRA Logic.eq_refl Logic.eq_refl).
 - left. exact (RFJointRegister.sh RFShift.SRL Logic.eq_refl Logic.eq_refl).
 - left. apply (RFJointRegister.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 13));try reflexivity.
   do 13 right. by left.
 - left. apply (RFJointRegister.lt RFCompare.SLTU). by right;left.
 - left. apply (RFJointRegister.lt RFCompare.SLT). by left.
 - left. exact (RFJointRegister.sh RFShift.SLL Logic.eq_refl Logic.eq_refl).
 - left. apply (RFJointRegister.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 14));try reflexivity.
   do 14 right. by left.
 - left. apply (RFJointRegister.alu (nth (RFArithmetic.Family RFArithmetic.MulHi 51691%num 51690%num 51692%num 51694%num 51693%num 30773%num 50550%num) RFArithmetic.families 15));try reflexivity.
   do 15 right. by left.
Qed.
Theorem accepts e u w x older out :
 List.In out standard -> selected e u=Some out -> wrote (index e) w=true ->
 RFCommit.owner (x::older)=Some x ->
 Store.acc 8279%num w=from_nat 3 (fu out) ->
 Store.acc 76115%num x=from_nat 7 (op out) ->
 (forall r,RFJointOperands.issued r u w [::] x older) ->
 RFJointRegister.accepts e u w (x::older) \/ RFJointWide.accepts e u w (x::older).
Proof.
 move=> K Sel Hit Own Unit Tag Pair. have [U [R|W]]:=witness _ K.
 - rewrite U in Unit. left.
   exact (RFJointRegister.commit _ _ _ _ _ _ x [::] older R Sel Hit Logic.eq_refl Own Unit Tag Pair).
 - rewrite U in Unit. right.
   exact (RFJointWide.commit _ _ _ _ _ _ x [::] older _ _ W Sel Hit Logic.eq_refl Own Unit Tag
     (conj I (Pair false)) (conj I (Pair true))).
Qed.
Print Assumptions accepts.
End RFJointRegisterALU.
