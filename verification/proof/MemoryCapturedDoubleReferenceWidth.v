From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require EXMemoryHeadReferenceWidth ReferenceMemoryZeroStoreInstruction MemoryZeroStoreInstruction ReferenceMemoryWidthFromMask.
Module MemoryCapturedDoubleReferenceWidth.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Theorem same_owner_double_width choices k states tokens stores phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)captured:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores captured ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern 3(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7 64.
Proof.
 move=> History Legal Same Valid Pattern.
 have Intrinsic:=EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.same_owner_payload_reference_width MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k states tokens stores phase previous edge_inputs view captured History Legal Same Valid.
 have[Member[Mask Literal]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors 3(erefl true).
 have Match:andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3))=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3).
 { change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_mask(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3))=ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_literal(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3)).
   rewrite Mask Literal. exact Pattern. }
 have Width:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.write_valid_width view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 3)Member Match Valid.
 change(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 64)in Width.
 change(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured))in Intrinsic.
 rewrite -Intrinsic. exact Width.
Qed.
Print Assumptions same_owner_double_width.
End MemoryCapturedDoubleReferenceWidth.
