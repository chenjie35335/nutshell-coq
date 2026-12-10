From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSRProofSupportMscratchCapturedIssue CSRProofSupportMscratchOperandTransport EXIssuePayloadHistory DUTZeroIndexForwarding DUTRFForwardedOperands CSRRegisterSourceKindRoute CSRRegisterSourceKindDecode MscratchInstructionFields MstatusBitProjection DecoderMaskProjection MscratchWriteOwnerHistory CSRProofSupportMscratchPureReadSimulation.
Module CSRProofSupportMscratchEncodedZero.
Lemma pattern_fit op word :
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (LoCircuit.LoCircuit.fit (Fuint 64) word) <->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op word.
Proof.
 unfold CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern.
 rewrite MstatusBitProjection.MstatusBitProjection.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 rewrite (low_low _ (leqnn 64)). reflexivity.
Qed.
Local Lemma actual_issue_zero {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc 8099%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 5 ->
 Store.acc 8103%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 Store.acc 8326%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 intros Index Kind.
 have [ex1 [wb1 [ex2 [wb2 [Flags [Left Right]]]]]]:=DUTRFForwardedOperands.DUTRFForwardedOperands.actual_register_source_operands _ _ _ _ _ view.
 have [E1 [W1 [E2 W2]]]:=Flags.
 have EX:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46007 view Index.
 have WB:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46181 view Index.
 rewrite E1 in EX. injection EX as ExFalse. subst ex1.
 rewrite W1 in WB. injection WB as WbFalse. subst wb1.
 rewrite (Left Kind).
 unfold DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded,DUTRFForwardedOperands.DUTRFForwardedOperands.bank_value.
 cbn [DUTRFIndexedReadCore.DUTRFIndexedReadCore.read_index]. rewrite Index. reflexivity.
Qed.
Theorem same_history_encoded_zero_source choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) owner op :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 19 15 (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 Store.acc 41541%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=zeros 64.
Proof.
 intros History Slot Class Operation Pattern FieldZero.
 have [issue [enqueue [second [source [At [Issue [Earlier [Capture [Word [Function [Kind Index]]]]]]]]]]]:=
 CSRProofSupportMscratchCapturedIssue.CSRProofSupportMscratchCapturedIssue.same_history_captured_source choices k states tokens stores previous inputs view owner History Slot.
 rewrite Word in Pattern FieldZero. apply (proj1 (pattern_fit op _)) in Pattern.
 rewrite Operation in Function.
 have Saved:=Capture.
 destruct Capture as [older [samples [past [prior [capture [Prefix [Same [position [Position Event]]]]]]]]]. subst source.
 have FunctionSource:LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.input_id second) (ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 7 op.
 { symmetry. exact Function. }
 have PatternSource:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op
 (Store.acc (DUTRawRegisterSource.DUTRawRegisterSource.instruction second) (ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { exact Pattern. }
 have FieldSource:extract 19 15 (DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second (ActualRegisterLane.ActualRegisterLane.lane_store capture))=zeros 5.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word.
   rewrite (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 19 15 (erefl true)). exact FieldZero. }
 have [InputKind ZeroIndex]:=CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.capture_zero_source capture op second Class FunctionSource PatternSource FieldSource.
 have [ActualKind _]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture second.
 rewrite -ActualKind InputKind in Kind. rewrite ZeroIndex in Index.
 destruct Issue as [issue_previous [issue_inputs [issue_states [issue_origins [issue_view [IssuePast [IssueSame IssueActive]]]]]]]. subst issue.
 have OperandZero:=actual_issue_zero issue_view Index Kind.
 have Payload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices k states tokens stores History
 (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) 2 (erefl true) owner Slot.
 rewrite At in Payload. cbn [EXFunctionHistory.EXFunctionHistory.field_value EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width] in Payload.
 rewrite CSRProofSupportMscratchOperandTransport.CSRProofSupportMscratchOperandTransport.actual_csr_source Payload OperandZero
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Lemma actual_instruction_zimm_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 extract 19 15 (Store.acc 41537%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=
 extract 19 15 (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 rewrite (MscratchWriteOwnerHistory.MscratchWriteOwnerHistory.instruction_from_ex view).
 have Bound:is_true (leq 20 64) by reflexivity.
 rewrite /extract MstatusBitProjection.MstatusBitProjection.fit_uint_low (low_low _ Bound). reflexivity.
Qed.
Theorem same_history_encoded_zero_operand choices k states tokens stores previous inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) owner op :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 List.In op CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.operations ->
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 op ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 extract 19 15 (Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5 ->
 CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.zero_operand op (ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 intros History Slot Class Operation Pattern FieldZero.
 have FullClass:List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations.
 { unfold CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.operations in Class.
   destruct Class as [E|[E|[E|[E|False]]]];try contradiction;subst op;
   unfold CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations;cbn [List.In];tauto. }
 unfold CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.operations in Class.
 destruct Class as [E|[E|[E|[E|False]]]];try contradiction;subst op;
 cbn [CSRProofSupportMscratchPureReadSimulation.CSRProofSupportMscratchPureReadSimulation.zero_operand].
 - exact (same_history_encoded_zero_source choices k states tokens stores previous inputs view owner 2 History Slot FullClass Operation Pattern FieldZero).
 - exact (same_history_encoded_zero_source choices k states tokens stores previous inputs view owner 3 History Slot FullClass Operation Pattern FieldZero).
 - rewrite actual_instruction_zimm_field. exact FieldZero.
 - rewrite actual_instruction_zimm_field. exact FieldZero.
Qed.
Print Assumptions same_history_encoded_zero_operand.
Print Assumptions pattern_fit.
Print Assumptions same_history_encoded_zero_source.
End CSRProofSupportMscratchEncodedZero.
