From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTMemoryReportAddressOwnerStep DUTDoubleRequestAlignment DUTMemoryRequestAddress OpcodeWordProjection MemoryReceiptActualRequestAlignment.
Module MemoryReceiptDoubleCapturedAlignment.







Theorem actual_captured_address_low3 {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 low 3(LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 103%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=low 3(Store.acc 44957%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:3<=39)).
 rewrite(DUTMemoryRequestRouting.DUTMemoryRequestRouting.request_103_source view)ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:3<=39)).
 exact(OpcodeWordProjection.OpcodeWordProjection.extract_node_low choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)45254%num 44957%num 64 38 3(erefl true)
 (DUTMemoryRequestAddress.DUTMemoryRequestAddress.field_type view 44957%num(Fuint 64)ltac:(cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.typed_fields List.In];tauto))
 (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 45254%num(@Eprim_unop VarOrder.T(Uextr 38 0)(@Eref VarOrder.T 44957%num)) ltac:(apply DUTMemoryRequestAddress.DUTMemoryRequestAddress.statement_pending;cbn[DUTMemoryRequestAddress.DUTMemoryRequestAddress.statements List.In];tauto))).
Qed.
Theorem witnessed_double_captured_address_aligned choices stores captured:
 EXMemoryReportJointWitness.EXMemoryReportJointWitness.witnessed choices stores captured ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7 64 ->
 low 3(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=zeros 3.
Proof.
 move=>Witness Width.
 have[Request Rest]:=MemoryReceiptActualRequestAlignment.MemoryReceiptActualRequestAlignment.witnessed_actual_request_alignment choices stores captured Witness.
 destruct Witness as[older[inputs[states[tokens[origin[view[History[Same[Token[Maps Gate]]]]]]]]]].
 have Aligned:=DUTDoubleRequestAlignment.DUTDoubleRequestAlignment.actual_double_request_low3_zero view(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)ltac:(rewrite -Same;exact Request)ltac:(rewrite -Same;exact Width).
 unfold DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address. rewrite Same actual_captured_address_low3. exact Aligned.
Qed.
End MemoryReceiptDoubleCapturedAlignment.
Print Assumptions MemoryReceiptDoubleCapturedAlignment.witnessed_double_captured_address_aligned.
