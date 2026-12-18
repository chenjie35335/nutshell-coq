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
From NutFixed Require Import RFPortLoadValues ForwardNodes.
From NutFixed Require Import RFPortLoadHistoryControl.
Module RFJointLoadPartial.
Import ReferenceLoads CSRRead RFLoadControl.
Local Opaque lo_module_0_stmts dictionary TE.vtyp S.base S.table C.reg_ids C.type_env C.pending regs steps control.
Section Runtime.
Context {choices phase states state te} (snap:S.snapshot choices phase states state te).
Local Notation s := (C.current_values state).
Lemma gates op : Store.acc 80153%num s=zeros 3 -> Store.acc 76067%num s=tagbits op ->
 Store.acc 80169%num s=tagbits op -> Store.acc 80519%num s=[::narrow op].
Proof.
 move=> Idle Code Fun.
 have [a A]:=bit1 (Store.acc 76071%num s) ltac:(by rewrite (path_value snap _ _ _ _ p76059) T.fit_uint_low size_low).
 have [b B]:=bit1 (Store.acc 80174%num s) ltac:(by rewrite (path_value snap _ _ _ _ p80162) T.fit_uint_low size_low).
 have Facts:V.frontier_facts te s (seed op a b).
 { constructor;first exact (conj (wire snap _ _ t80141) Idle).
   constructor;first exact (conj (wire snap _ _ t76055) Code).
   constructor;first exact (conj (wire snap _ _ t80157) Fun).
   constructor;first exact (conj (wire snap _ _ t76059) A).
   constructor;first exact (conj (wire snap _ _ t80162) B). constructor. }
 have /andP [SC /andP [AMO Part]] := checked op a b.
 have Eq:=equations snap _ valid.
 exact (V.checked_value_target_sound _ _ _ _ choices phase [::] te s Facts Eq Part).
Qed.
Theorem actual op : Store.acc 80153%num s=zeros 3 -> Store.acc 8366%num s=tagbits op ->
 Store.acc 80519%num s=[::narrow op].
Proof.
 move=> Idle Code.
 have Ex:Store.acc 76067%num s=tagbits op by rewrite (path_value snap _ _ _ _ p76055) Code; destruct op.
 exact (gates op Idle Ex (function snap op Idle Ex)).
Qed.
End Runtime.
Print Assumptions actual.
End RFJointLoadPartial.
