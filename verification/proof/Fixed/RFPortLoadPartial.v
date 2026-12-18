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
From NutFixed Require Import RFPortLoadBindings RFPortLoadOffset RFPortLoadReferenceFormat RFPortLoadReferenceShift RFPortLoadReferenceMasks RFPortLoadSelect.
Module RFLoadPartial.
Lemma shift_agreement offset address word:
 size word=64 ->low 3 address=from_nat 3(DUTLoadByteOffsetGuards.code offset) ->DUTLoadByteOffsetGuards.shifted offset word=RefLoadShiftMath.read_shift address word.
Proof.
 move=>Width Word. unfold RefLoadShiftMath.read_shift. rewrite Word.
 have Amount:to_nat(cat(zeros 3)(from_nat 3(DUTLoadByteOffsetGuards.code offset)))=8*DUTLoadByteOffsetGuards.code offset by destruct offset;reflexivity.
 have Bound:8*DUTLoadByteOffsetGuards.code offset<=size word by rewrite Width;destruct offset.
 rewrite Amount(@shrB_cat word (8*DUTLoadByteOffsetGuards.code offset) Bound).
 have Low:low 64 word=word by rewrite -{1}Width low_size.
 unfold DUTLoadByteOffsetGuards.shifted,extract,zext. rewrite Low Width. destruct offset;reflexivity.
Qed.
(* Match source read words and byte offsets, then derive equality of the
   actual narrow results. No formatted result equality is a premise. *)
Theorem actual_partial_results
 {choices phase0 old0 input0 states0 phase1 old1 input1 states1}
 (dut:ActualFlatEdgeView.edge_view choices phase0 old0 input0 states0)
 (reference:ActualFlatEdgeView.edge_view choices phase1 old1 input1 states1) kind :
 Store.acc 80169%num(ActualRegisterLane.lane_store dut)=from_nat 7(DUTLoadFormatGuards.code kind) ->
 Store.acc 80448%num(ActualRegisterLane.lane_store dut)=Store.acc 53066%num(ActualRegisterLane.lane_store reference) ->
 low 3(Store.acc 80459%num(ActualRegisterLane.lane_store dut))=
 low 3(Store.acc(RefLoadShift.address kind)(ActualRegisterLane.lane_store reference)) ->
 Store.acc 80518%num(ActualRegisterLane.lane_store dut)=
 Store.acc(ReferenceNarrowLoadDataShape.leaf kind)(ActualRegisterLane.lane_store reference).
Proof.
 move=>Function ReadWord AddressOffset.
 have [offset [Selected Formatted]]:=DUTLoadByteOffsetSelect.actual_narrow_shape dut kind Function.
 have [_ Width]:=RefLoadShiftMath.actual_raw reference.
 have Offset:low 3(Store.acc(RefLoadShift.address kind)(ActualRegisterLane.lane_store reference))=
   from_nat 3(DUTLoadByteOffsetGuards.code offset).
 { by rewrite -AddressOffset. }
 by rewrite Formatted (RefLoadMasks.actual_response_leaf reference kind) ReadWord
   (shift_agreement offset _ _ Width Offset).
Qed.
Print Assumptions shift_agreement.
Print Assumptions actual_partial_results.
End RFLoadPartial.
