From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CompressedMemoryReceiptWidth EXMemoryHeadReferenceWidth ReferenceMemoryZeroStoreInstruction.
Module CompressedMemoryCapturedReferenceWidth.
Definition index op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW=>11|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>12|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP=>15|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>16|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSW=>13|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSD=>14|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSWSP=>17|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CSDSP=>18 end.
Definition descriptor op:=nth(ReferenceMemoryZeroStoreInstruction.ReferenceMemoryZeroStoreInstruction.descriptor 0)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors(index op).
Lemma descriptor_member op:List.In(descriptor op)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors.
Proof. destruct op;[do 11 right|do 12 right|do 15 right|do 16 right|do 13 right|do 14 right|do 17 right|do 18 right];left;reflexivity. Qed.
Lemma descriptor_width op:ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width(descriptor op)=CompressedMemoryReceiptWidth.CompressedMemoryReceiptWidth.width op.
Proof. destruct op;reflexivity. Qed.
Lemma descriptor_mask op:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask(descriptor op)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(CompressedMemoryReceiptWidth.CompressedMemoryReceiptWidth.refrow op).
Proof. destruct op;reflexivity. Qed.
Lemma descriptor_literal op:ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal(descriptor op)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal(CompressedMemoryReceiptWidth.CompressedMemoryReceiptWidth.refrow op).
Proof. destruct op;reflexivity. Qed.
Lemma descriptor_pattern op word:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op word ->andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask(descriptor op))=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal(descriptor op).
Proof. move=>Pattern. rewrite descriptor_mask descriptor_literal. exact(CompressedMemoryReceiptWidth.CompressedMemoryReceiptWidth.ref_pattern op word Pattern). Qed.
Theorem actual_width q choices k states tokens stores phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)captured op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXMemoryReportLegalCapture.EXMemoryReportLegalCapture.legal_payload stores captured ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured ->
 is_zero(Store.acc(EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.reference_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(CompressedMemoryReceiptWidth.CompressedMemoryReceiptWidth.width op).
Proof.
 move=>History Legal Same Valid Selected.
 have Intrinsic:=EXMemoryHeadReferenceWidth.EXMemoryHeadReferenceWidth.same_owner_payload_reference_width q choices k states tokens stores phase previous edge_inputs view captured History Legal Same Valid.
 have Pattern:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.selected_raw_pattern view op Selected.
 have[_ Decoded]:=CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.active_instruction view op Selected.
 rewrite -Decoded in Pattern.
 have Match:=descriptor_pattern op _ Pattern.
 rewrite -Intrinsic -descriptor_width.
 destruct q.
 - exact(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.read_valid_width view(descriptor op)(descriptor_member op)Match Valid).
 - exact(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.write_valid_width view(descriptor op)(descriptor_member op)Match Valid).
Qed.
End CompressedMemoryCapturedReferenceWidth.
