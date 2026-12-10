From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTMemoryReportWidthMap EXMemoryHeadReferenceWidth ReferenceMemoryZeroStoreInstruction MemoryZeroStoreInstruction ReferenceMemoryWidthFromMask.
Module MemoryCapturedFormatReferenceWidth.
Local Opaque TE.vtyp LoCircuit.LoCircuit.type_env.
Definition funct(a b:bool):nat:=if b then(if a then 3 else 2)else(if a then 1 else 0).
Lemma funct_bound a b:funct a b<4.
Proof. destruct a,b;reflexivity. Qed.
Theorem same_owner_format_width choices k states tokens stores phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)captured a b:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores captured ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured ->
 is_zero(Store.acc 8774%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern(funct a b)(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(DUTMemoryReportWidthMap.DUTMemoryReportWidthMap.bits_width a b).
Proof.
 move=> History Legal Same Valid Pattern.
 have Intrinsic:=EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.same_owner_payload_reference_width MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue choices k states tokens stores phase previous edge_inputs view captured History Legal Same Valid.
 have[Member[Mask Literal]]:=ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptors(funct a b)(funct_bound a b).
 have Match:andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.source_word view)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor(funct a b)))=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor(funct a b)).
 { change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_mask(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor(funct a b)))=ReferenceMemoryStoreMaskDisjoint.ReferenceMemoryStoreMaskDisjoint.dut_literal(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor(funct a b))).
   rewrite Mask Literal. exact Pattern. }
 have Width:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.write_valid_width view(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor(funct a b))Member Match Valid.

 change(Store.acc 9119%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured))in Intrinsic.
 rewrite -Intrinsic. destruct a,b;exact Width.
Qed.
Print Assumptions same_owner_format_width.
End MemoryCapturedFormatReferenceWidth.
