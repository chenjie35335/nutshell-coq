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
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutFixed Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutFixed Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutFixed Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutFixed Require Import RFPortLoadBindings RFPortLoadRoute RFPortLoadReference RFPortLoadSelect RFPortLoadOffset RFPortLoadPartial RFPortLoadReferenceShift.
From NutFixed Require Import MemoryDataRequest RFPortLoadHistoryOffset.
Module RFLoadLow.
Module A := RFLoadOffset.
Module T := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma sum a b c d : low 3 a=low 3 c -> low 3 b=low 3 d ->
 low 3 (LoFirrtl.addB_ext a b)=low 3 (LoFirrtl.addB_ext c d).
Proof.
 move=> Base Offset. apply to_Zpos_inj_ss; first by rewrite !size_low.
 rewrite -(@to_Zpos_mod_pow2 (LoFirrtl.addB_ext a b) 3)
   -(@to_Zpos_mod_pow2 (LoFirrtl.addB_ext c d) 3)
   !LoFirrtl.to_Zpos_addB_ext.
 rewrite (Z.add_mod (to_Zpos a) (to_Zpos b) (2^3)%Z ltac:(discriminate))
   (Z.add_mod (to_Zpos c) (to_Zpos d) (2^3)%Z ltac:(discriminate)).
 by rewrite !(@to_Zpos_mod_pow2 _ 3) Base Offset.
Qed.
Definition operands op r d :=
 Store.acc 80153%num d=zeros 3 /\
 low 3 (Store.acc 7574%num d)=low 3 (A.base op r) /\
 low 3 (Store.acc 7570%num d)=low 3 (A.offset r).
Lemma address_low {choices phase previous inputs states} (v:edge_view choices phase previous inputs states) op r :
 operands op r (lane_store v) ->
 low 3 (Store.acc 80172%num (lane_store v)) = low 3 (A.requested op r).
Proof.
 move=> [Idle [Base Offset]].
 have Req := A.A.Req.idle_request_address v Idle. rewrite (A.request v) in Req.
 have Cut:=f_equal (low 3) Req. rewrite !A.small // in Cut.
 rewrite Cut /A.requested /A.A.effective (A.small 64 _ Logic.eq_refl).
 apply sum; by rewrite A.small.
Qed.
Print Assumptions address_low.
End RFLoadLow.
