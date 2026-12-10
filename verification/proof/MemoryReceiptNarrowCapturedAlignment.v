From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryReportAddressOwnerStep DUTHalfRequestAlignment DUTWordRequestAlignment ReferenceNarrowLoadDataShape DUTLoadFormatGuards DUTMemoryRequestAddress OpcodeWordProjection MemoryReceiptActualRequestAlignment.
Module MemoryReceiptNarrowCapturedAlignment.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module W:=EXMemoryReportJointWitness.EXMemoryReportJointWitness.
Module O:=DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.
Theorem actual_captured_address_low1 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 low 1(C.fit(Fuint 39)(Store.acc 103%num(A.lane_store view)))=low 1(Store.acc 44957%num(A.lane_store view)).
Proof.
 rewrite P.fit_uint_low(low_low _ (erefl true:1<= 39)).
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_103_source view)P.fit_uint_low(low_low _ (erefl true:1<= 39)).
 exact(OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase[::](V.view_types view)(A.lane_store view)45254%num 44957%num 64 38 1(erefl true)
 (DUTMemoryRequestAddress.DUTMemoryRequestAddress.field_type view 44957%num(Fuint 64)ltac:(cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.typed_fields List.In];tauto))
 (V.view_nodes view 45254%num(@Eprim_unop VarOrder.T(Uextr 38 0)(@Eref VarOrder.T 44957%num)) ltac:(apply DUTMemoryRequestAddress.DUTMemoryRequestAddress.statement_pending;cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.statements List.In];tauto))).
Qed.
Theorem witnessed_half_captured_address_aligned choices stores captured:
 W.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(J.capture_write captured)(J.capture_store captured)=from_nat 7 16 ->
 low 1(O.captured_address captured)=zeros 1.
Proof.
 move=>Witness Width.
 have[Request Rest]:=MemoryReceiptActualRequestAlignment.MemoryReceiptActualRequestAlignment.witnessed_actual_request_alignment choices stores captured Witness.
 destruct Witness as[older[inputs[states[tokens[origin[view[History[Same[Token[Maps Gate]]]]]]]]]].
 have Aligned:=DUTHalfRequestAlignment.DUTHalfRequestAlignment.actual_half_request_low1_zero view(J.capture_write captured)ltac:(rewrite -Same;exact Request)ltac:(rewrite -Same;exact Width).
 unfold O.captured_address. rewrite Same actual_captured_address_low1. exact Aligned.
Qed.
Theorem actual_captured_address_low2 {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 low 2(C.fit(Fuint 39)(Store.acc 103%num(A.lane_store view)))=low 2(Store.acc 44957%num(A.lane_store view)).
Proof.
 rewrite P.fit_uint_low(low_low _ (erefl true:2<= 39)).
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_103_source view)P.fit_uint_low(low_low _ (erefl true:2<= 39)).
 exact(OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase[::](V.view_types view)(A.lane_store view)45254%num 44957%num 64 38 2(erefl true)
 (DUTMemoryRequestAddress.DUTMemoryRequestAddress.field_type view 44957%num(Fuint 64)ltac:(cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.typed_fields List.In];tauto))
 (V.view_nodes view 45254%num(@Eprim_unop VarOrder.T(Uextr 38 0)(@Eref VarOrder.T 44957%num)) ltac:(apply DUTMemoryRequestAddress.DUTMemoryRequestAddress.statement_pending;cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.statements List.In];tauto))).
Qed.
Theorem witnessed_word_captured_address_aligned choices stores captured:
 W.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(J.capture_write captured)(J.capture_store captured)=from_nat 7 32 ->
 low 2(O.captured_address captured)=zeros 2.
Proof.
 move=>Witness Width.
 have[Request Rest]:=MemoryReceiptActualRequestAlignment.MemoryReceiptActualRequestAlignment.witnessed_actual_request_alignment choices stores captured Witness.
 destruct Witness as[older[inputs[states[tokens[origin[view[History[Same[Token[Maps Gate]]]]]]]]]].
 have Aligned:=DUTWordRequestAlignment.DUTWordRequestAlignment.actual_word_request_low2_zero view(J.capture_write captured)ltac:(rewrite -Same;exact Request)ltac:(rewrite -Same;exact Width).
 unfold O.captured_address. rewrite Same actual_captured_address_low2. exact Aligned.
Qed.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module S:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Definition alignment_bits(k:K.kind):nat:=match k with K.SignedByte|K.UnsignedByte=>0|K.SignedHalf|K.UnsignedHalf=>1|_=>2 end.
Theorem witnessed_narrow_captured_address_aligned kind choices stores captured:
 W.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(J.capture_write captured)(J.capture_store captured)=from_nat 7(S.width kind) ->
 low(alignment_bits kind)(O.captured_address captured)=zeros(alignment_bits kind).
Proof.
 destruct kind;move=>Witness Width.
 - change(low 0(O.captured_address captured)=zeros 0). by rewrite low0.
 - exact(witnessed_half_captured_address_aligned choices stores captured Witness Width).
 - exact(witnessed_word_captured_address_aligned choices stores captured Witness Width).
 - change(low 0(O.captured_address captured)=zeros 0). by rewrite low0.
 - exact(witnessed_half_captured_address_aligned choices stores captured Witness Width).
 - exact(witnessed_word_captured_address_aligned choices stores captured Witness Width).
Qed.
End MemoryReceiptNarrowCapturedAlignment.
Print Assumptions MemoryReceiptNarrowCapturedAlignment.witnessed_narrow_captured_address_aligned.
