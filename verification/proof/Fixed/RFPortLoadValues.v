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
Module RFLoadValues.
Import ReferenceLoads.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Definition read_word op d := match byte_kind op with Some _=>Store.acc 80448%num d|None=>C.fit(Fuint 64)(Store.acc 1064%num d) end.
Definition controls op d := is_zero(Store.acc 80211%num d)=true /\ is_zero(Store.acc 80213%num d)=true /\
 is_zero(Store.acc 80519%num d)=(match byte_kind op with Some _=>false|None=>true end).
Definition inputs op r d := read_word op d=Store.acc 53066%num r /\
 match byte_kind op with Some _=>low 3(Store.acc 80459%num d)=low 3(Store.acc(address op)r)|None=>low 3(Store.acc(address op)r)=zeros 3 end.
Lemma narrow_tag op kind : byte_kind op=Some kind -> tag op=DUTLoadFormatGuards.code kind.
Proof. destruct op;cbn[byte_kind tag];move=>Kind;inversion Kind;reflexivity. Qed.
Lemma result_width {choices phase old sample states}(v:ActualFlatEdgeView.edge_view choices phase old sample states) op :
 size(Store.acc(output op)(ActualRegisterLane.lane_store v))=64.
Proof.
 rewrite(ReferenceLoads.actual_value v op)/calculate.
 case:(byte_kind op)=>[kind|].
 - exact(DUTLoadNarrowFormatSelect.calculate_size kind _).
 - by rewrite/RefLoadShiftMath.read_shift size_shrB (proj2(RefLoadShiftMath.actual_raw v)).
Qed.
Lemma aligned_shift address word : low 3 address=zeros 3 -> RefLoadShiftMath.read_shift address word=word.
Proof. move=>Zero. rewrite/RefLoadShiftMath.read_shift Zero. change(shrB 0 word=word). reflexivity. Qed.
Theorem narrow_result
 {choices p0 old0 i0 s0 p1 old1 i1 s1}
 (dut:ActualFlatEdgeView.edge_view choices p0 old0 i0 s0)
 (reference:ActualFlatEdgeView.edge_view choices p1 old1 i1 s1) op kind :
 byte_kind op=Some kind ->
 Store.acc 80169%num(ActualRegisterLane.lane_store dut)=from_nat 7(tag op) ->
 Store.acc 80448%num(ActualRegisterLane.lane_store dut)=Store.acc 53066%num(ActualRegisterLane.lane_store reference) ->
 low 3(Store.acc 80459%num(ActualRegisterLane.lane_store dut))=low 3(Store.acc(address op)(ActualRegisterLane.lane_store reference)) ->
 Store.acc 80518%num(ActualRegisterLane.lane_store dut)=Store.acc(output op)(ActualRegisterLane.lane_store reference).
Proof.
 move=>Kind Function Word AddressOffset.
 rewrite(narrow_tag op kind Kind)in Function.
 have[offset[Selected Formatted]]:=DUTLoadByteOffsetSelect.actual_narrow_shape dut kind Function.
 have[_ Width]:=RefLoadShiftMath.actual_raw reference.
 have Offset:low 3(Store.acc(address op)(ActualRegisterLane.lane_store reference))=from_nat 3(DUTLoadByteOffsetGuards.code offset).
 { by rewrite -AddressOffset. }
 by rewrite(ReferenceLoads.actual_value reference op)/ReferenceLoads.calculate Kind Formatted Word (RFLoadPartial.shift_agreement offset _ _ Width Offset).
Qed.
Theorem actual_value
 {choices p0 old0 i0 s0 p1 old1 i1 s1}
 (dut:ActualFlatEdgeView.edge_view choices p0 old0 i0 s0)
 (reference:ActualFlatEdgeView.edge_view choices p1 old1 i1 s1) op :
 Store.acc 80169%num(ActualRegisterLane.lane_store dut)=from_nat 7(tag op) ->
 controls op (ActualRegisterLane.lane_store dut) ->
 inputs op (ActualRegisterLane.lane_store reference) (ActualRegisterLane.lane_store dut) ->
 Store.acc(output op)(ActualRegisterLane.lane_store reference)=Store.acc 76392%num(ActualRegisterLane.lane_store dut).
Proof.
 move=>Function [SC[AMO Partial]][Word Offset].
 rewrite/read_word in Word.
 rewrite(DUTLoadResultRoute.actual_result_cases dut)/DUTLoadResultRoute.selected_data SC AMO.
 case Kind:(byte_kind op)=>[kind|] in Partial Word Offset.
 - rewrite Partial (narrow_result dut reference op kind Kind Function Word Offset).
   exact(esym(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (result_width reference op))).
 - rewrite Partial (ReferenceLoads.actual_value reference op)/ReferenceLoads.calculate Kind (aligned_shift _ _ Offset).
   exact(esym Word).
Qed.
Print Assumptions actual_value.
End RFLoadValues.
