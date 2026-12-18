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
From NutFixed Require Import RFPortJointCompressedTable RFPortJointWBEvaluate RFPortJointCompressedSelect
 RFPortJointCompressedLiteral RFPortJointPacket RFPortJointFormat RFPortJointLiteral.
Module RFJointCompressedBytes.
Import RFLoadPattern CSRPortQueueRead.CSRPortQueueRead CSRPortQueuePush.CSRPortQueuePush ReferenceLoads.
(* Map the true stack flag to the frozen row constructor. *)
Definition key (sp:bool):=if sp then CLW else CLWSP.
Lemma pair sp b:pattern (key sp) b -> extract 1 0 b=[::false;sp].
Proof.
 move=> Pat. have Mask:extract 1 0 (mask_for (key sp))=ones (1-0+1) by destruct sp;vm_compute.
 have Bits:extract 1 0 (code (key sp))=[::false;sp] by destruct sp;vm_compute.
 rewrite -Bits. exact (DecoderMaskExtract.fitted_masked_match_field 1 0 64 b _ _ Logic.eq_refl Mask Pat).
Qed.
Lemma answer sp:RFJointWBEvaluate.evaluate (mask_for (key sp)) (code (key sp))
 RFJointCompressedTable.bottom RFJointCompressedTable.table=Some (RFJointCompressedSelect.value sp).
Proof. destruct sp;vm_compute;reflexivity. Qed.
Lemma size64 sp:size (mask_for (key sp))=64.
Proof. apply size_from_nat. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Theorem packet {choices phase states st te} (snap:S.snapshot choices phase states st te) sp :
 let s:=C.current_values st in pattern (key sp) (Store.acc 83858%num s) ->
 decoded Immediate true s=RFJointFormat.value (RFJointCompressedLiteral.code sp) (low 32 (Store.acc 83858%num s)).
Proof.
 move=> s Pat.
 have Ctrl:=RFJointCompressedTable.selected snap _ _ _ (size64 sp) Pat (answer sp).
 have Sel:=RFJointCompressedSelect.path snap sp (pair sp _ Pat) Ctrl.
 have E:=RFJointPacket.packet snap true _ Sel.
 rewrite (CSRPortDecoderPaths.CSRPortDecoderPaths.word_value snap true) in E.
 exact (Logic.eq_trans E (f_equal (RFJointFormat.value (RFJointCompressedLiteral.code sp)) (RFJointWBSource.shrink (Store.acc 83858%num s)))).
Qed.
Theorem literal {choices phase states st te} (snap:S.snapshot choices phase states st te) e sp:
 let s:=C.current_values st in RFLocalStep.selected e s=Some (ReferenceLoads.output (key sp)) ->
 RFJointLiteral.selected s (RFJointCompressedLiteral.code sp) 52564%num.
Proof.
 move=> s Choice. have [Live [Pulse _]]:=RFJointReadSource.source _ _ _ Choice.
 apply (RFJointCompressedLiteral.literal snap sp Live). by destruct sp.
Qed.
Print Assumptions packet.
Print Assumptions literal.
End RFJointCompressedBytes.
