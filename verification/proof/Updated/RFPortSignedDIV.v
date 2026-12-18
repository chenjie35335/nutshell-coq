From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider. From NutProof Require Import MUL64Arithmetic.
From NutProof Require SignedQuotientMagnitudeAgreement.
From NutUpdated Require Import RFPortDivUnsigned RFPortSignedOutput RFPortSignedReferenceSelect
 RFPortSignedLaunch RFPortSignedOwner.
(* DUTDIVUSelectedResult with the signed non-word tag. The two tags use
   the same quotient lane. Sign restoration takes place inside the divider. *)
Module DUTDIVSelectedResult.
Ltac member:=cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 4 ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=low 64(Store.acc 79640%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Base:=DUTDivideZeroResult.unword_quotient view 4 ltac:(cbn[DUTDivideControl.quotient_tags List.In];tauto)Function.
 have Word:=DUTDivideControl.control_value view 4 79630%num false ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto).
 have Mux:=DUTMULResult.mux64 view 79609%num 79630%num 79629%num 79628%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have Typ:=DUTMULResultTypes.field_type view 76379%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.lane_reference_connection view 76379%num 79609%num 64 ltac:(apply DUTMULResultBindings.pending;member)Typ.
 rewrite Out Mux Base !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite !(low_low _ (leqnn 64)).
Qed.
End DUTDIVSelectedResult.
Module RFSignedDIV.
Import RFSignedOwner.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Definition output (_:unit):=51559%num.
Definition tag (_:unit):=4.
Definition conditions (_:unit) s d past :=
 exists start, schedule (low 64 (Store.acc 30773%num s)) (low 64 (Store.acc 50550%num s))
   start 64%Z d past.
Definition accepts:=RFMDU.accepts output tag conditions.
Lemma sign_math word left right :
 size word=64 ->
 to_Zpos word=RFDividerHistory.quotient (a (low 64 left)) (b (low 64 right)) ->
 (if is_zero [::negative (low 64 left) (low 64 right)] then word else negB word)=
 FixedDIVMath.isa_calculate left right.
Proof.
 move=> Width Raw.
 have Signed:=SignedQuotientMagnitudeAgreement.SignedQuotientMagnitudeAgreement.signed_quotient
   word left right Width Raw.
 change ((if is_zero [::negative (low 64 left) (low 64 right)] then word else negB word)=
 ReferenceDIVOverflowCompatibility.ReferenceDIVOverflowCompatibility.isa_calculate left right).
 rewrite -Signed /negative.
 by case: (low 64 right==zeros 64);case: (msb (low 64 left)==msb (low 64 right)).
Qed.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply (RFMDU.checked output tag conditions).
 move=> choices initial xs states older p0 old0 i0 p1 old1 i1 states1 d r k Log Op [start Steps].
 have [Q [_ [Raw _]]]:=RFSignedOwner.result _ _ _ _ _ _ _ _ _ Log Steps.
 unfold output. unfold tag in Op.
 rewrite (FixedDIVGuard.actual_value_unrestricted r)
  (DUTDIVSelectedResult.raw_result d Op)
  (DUTDividerQuotientSignRestoration.raw_quotient d) Q.
 symmetry. exact (sign_math _ _ _ (MDUDividerPackedObservation.low_width d) Raw).
Qed.
Print Assumptions sign_math.
Print Assumptions checked.
End RFSignedDIV.
