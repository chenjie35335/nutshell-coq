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
From NutFixed Require Import RFPortJointField.
From NutFixed Require Import RFPortLoadHistoryOffset RFPortLoadHistoryDecode RFPortJointImmPacket RFPortJointImmValue
 CSRPortDecoderPaths CSRPortQueueRead CSRPortQueuePush CSRPortDecoderFault RFPortJointWBSource.
Module RFJointLoadBytes.
Import RFLoadPattern CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush.
Lemma bits_set op: 4<=RFLoadOffset.idx op ->
 extract 1 0 (mask_for op)=ones (1-0+1) /\ extract 1 0 (code op)=[::true;true].
Proof. destruct op;move=>H;try discriminate H;vm_compute;split;reflexivity. Qed.
Lemma low_pair op b: 4<=RFLoadOffset.idx op -> pattern op b -> extract 1 0 b=[::true;true].
Proof.
 move=> Normal Pat. have [M T]:=bits_set op Normal.
 rewrite -T. exact (DecoderMaskExtract.fitted_masked_match_field 1 0 64 b _ _ Logic.eq_refl M Pat).
Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem packet {choices phase states st te} (snap:S.snapshot choices phase states st te) op :
 let s:=C.current_values st in 4<=RFLoadOffset.idx op ->
 pattern op (Store.acc 83858%num s) -> CSRPortDecoderFault.CSRPortDecoderFault.clear true s ->
 decoded Immediate true s=RFJointImmValue.immediate (low 32 (Store.acc 83858%num s)).
Proof.
 move=> s Normal Pat Clear.
 have [Tag _]:=RFLoadDecode.overrides snap true op Pat Clear.
 have [_ [_ M]]:=RFJointImmPacket.packet snap true Tag (low_pair op _ Normal Pat).
 rewrite M (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value snap true).
 unfold RFJointImmValue.immediate. by rewrite -(RFJointWBSource.shrink (Store.acc 83858%num s)).
Qed.
Print Assumptions packet.
End RFJointLoadBytes.
