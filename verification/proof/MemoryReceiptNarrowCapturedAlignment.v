From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryReportAddressOwnerStep DUTHalfRequestAlignment DUTWordRequestAlignment ReferenceNarrowLoadDataShape DUTLoadFormatGuards DUTMemoryRequestAddress OpcodeWordProjection MemoryReceiptActualRequestAlignment.
Module MemoryReceiptNarrowCapturedAlignment.







Theorem actual_captured_address_low1 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 1(firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 103%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=low 1(Store.acc 44957%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:1<= 39)).
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_103_source view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:1<= 39)).
 exact(OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)45254%num 44957%num 64 38 1(erefl true)
 (DUTMemoryRequestAddress.DUTMemoryRequestAddress.field_type view 44957%num(Fuint 64)ltac:(cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.typed_fields List.In];tauto))
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45254%num(@Eprim_unop VarOrder.T(Uextr 38 0)(@Eref VarOrder.T 44957%num)) ltac:(apply DUTMemoryRequestAddress.DUTMemoryRequestAddress.statement_pending;cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.statements List.In];tauto))).
Qed.
Theorem witnessed_half_captured_address_aligned choices stores captured:
 NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7 16 ->
 low 1(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=zeros 1.
Proof.
 move=>Witness Width.
 have[Request Rest]:=MemoryReceiptActualRequestAlignment.MemoryReceiptActualRequestAlignment.witnessed_actual_request_alignment choices stores captured Witness.
 destruct Witness as[older[inputs[states[tokens[origin[view[History[Same[Token[Maps Gate]]]]]]]]]].
 have Aligned:=DUTHalfRequestAlignment.DUTHalfRequestAlignment.actual_half_request_low1_zero view(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)ltac:(rewrite -Same;exact Request)ltac:(rewrite -Same;exact Width).
 unfold NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address. rewrite Same actual_captured_address_low1. exact Aligned.
Qed.
Theorem actual_captured_address_low2 {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 2(firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 103%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))=low 2(Store.acc 44957%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:2<= 39)).
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_103_source view)NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:2<= 39)).
 exact(OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase[::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)45254%num 44957%num 64 38 2(erefl true)
 (DUTMemoryRequestAddress.DUTMemoryRequestAddress.field_type view 44957%num(Fuint 64)ltac:(cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.typed_fields List.In];tauto))
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45254%num(@Eprim_unop VarOrder.T(Uextr 38 0)(@Eref VarOrder.T 44957%num)) ltac:(apply DUTMemoryRequestAddress.DUTMemoryRequestAddress.statement_pending;cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.statements List.In];tauto))).
Qed.
Theorem witnessed_word_captured_address_aligned choices stores captured:
 NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7 32 ->
 low 2(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=zeros 2.
Proof.
 move=>Witness Width.
 have[Request Rest]:=MemoryReceiptActualRequestAlignment.MemoryReceiptActualRequestAlignment.witnessed_actual_request_alignment choices stores captured Witness.
 destruct Witness as[older[inputs[states[tokens[origin[view[History[Same[Token[Maps Gate]]]]]]]]]].
 have Aligned:=DUTWordRequestAlignment.DUTWordRequestAlignment.actual_word_request_low2_zero view(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)ltac:(rewrite -Same;exact Request)ltac:(rewrite -Same;exact Width).
 unfold NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address. rewrite Same actual_captured_address_low2. exact Aligned.
Qed.


Definition alignment_bits(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):nat:=match k with NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>0|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>1|_=>2 end.
Theorem witnessed_narrow_captured_address_aligned kind choices stores captured:
 NutProof.EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.width kind) ->
 low(alignment_bits kind)(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=zeros(alignment_bits kind).
Proof.
 destruct kind;move=>Witness Width.
 - change(low 0(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=zeros 0). by rewrite low0.
 - exact(witnessed_half_captured_address_aligned choices stores captured Witness Width).
 - exact(witnessed_word_captured_address_aligned choices stores captured Witness Width).
 - change(low 0(NutProof.DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=zeros 0). by rewrite low0.
 - exact(witnessed_half_captured_address_aligned choices stores captured Witness Width).
 - exact(witnessed_word_captured_address_aligned choices stores captured Witness Width).
Qed.
End MemoryReceiptNarrowCapturedAlignment.
Print Assumptions MemoryReceiptNarrowCapturedAlignment.witnessed_narrow_captured_address_aligned.
