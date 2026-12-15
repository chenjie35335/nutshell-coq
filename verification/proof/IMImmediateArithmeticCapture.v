From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require LUICaptureFunctionFields LUISelectedSourceFields CaptureFunction64Fault ReferenceLUIInstructionFields SLTICaptureFunctionFields SLTISelectedSourceFields CaptureFunction2Fault ReferenceSLTISourceIndices SLTIUCaptureFunctionFields SLTIUSelectedSourceFields CaptureFunction3Fault ReferenceSLTIUSourceIndices SLLICaptureFunctionFields SLLISelectedSourceFields CaptureFunction1Fault ReferenceSLLISourceIndices SRLICaptureFunctionFields SRLISelectedSourceFields CaptureFunction5Fault ReferenceSRLISourceIndices SRAICaptureFunctionFields SRAISelectedSourceFields CaptureFunction13Fault ReferenceSRAISourceIndices SLLIWCaptureFunctionFields SLLIWSelectedSourceFields CaptureFunction33Fault ReferenceSLLIWUnblocked SRLIWCaptureFunctionFields SRLIWSelectedSourceFields CaptureFunction37Fault ReferenceSRLIWUnblocked SRAIWCaptureFunctionFields SRAIWSelectedSourceFields CaptureFunction45Fault ReferenceSRAIWUnblocked.
From NutProof Require MInstructionCaptureFUCause DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0 ALUWritebackPipelineContracts.
Module IMImmediateArithmeticCapture.




Inductive operation:=OpLUI|OpSLTI|OpSLTIU|OpSLLI|OpSRLI|OpSRAI|OpSLLIW|OpSRLIW|OpSRAIW.
Definition pattern op word:Prop:=match op with
|OpLUI=>LUIInstructionClassDecode.LUIInstructionClassDecode.pattern word
|OpSLTI=>SLTIInstructionClassDecode.SLTIInstructionClassDecode.pattern word
|OpSLTIU=>SLTIUInstructionClassDecode.SLTIUInstructionClassDecode.pattern word
|OpSLLI=>SLLIInstructionClassDecode.SLLIInstructionClassDecode.pattern word
|OpSRLI=>SRLIInstructionClassDecode.SRLIInstructionClassDecode.pattern word
|OpSRAI=>SRAIInstructionClassDecode.SRAIInstructionClassDecode.pattern word
|OpSLLIW=>SLLIWInstructionClassDecode.SLLIWInstructionClassDecode.pattern word
|OpSRLIW=>SRLIWInstructionClassDecode.SRLIWInstructionClassDecode.pattern word
|OpSRAIW=>SRAIWInstructionClassDecode.SRAIWInstructionClassDecode.pattern word
end.
Definition guard op:VarOrder.T:=match op with
|OpLUI=>33982%num
|OpSLTI=>34575%num
|OpSLTIU=>34500%num
|OpSLLI=>30114%num
|OpSRLI=>30039%num
|OpSRAI=>29962%num
|OpSLLIW=>29881%num
|OpSRLIW=>29801%num
|OpSRAIW=>29719%num
end.
Lemma pattern_fit op word:pattern op(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern op word.
Proof. destruct op.
 - exact(LUISelectedSourceFields.LUISelectedSourceFields.pattern_fit word).
 - exact(SLTISelectedSourceFields.SLTISelectedSourceFields.pattern_fit word).
 - exact(SLTIUSelectedSourceFields.SLTIUSelectedSourceFields.pattern_fit word).
 - exact(SLLISelectedSourceFields.SLLISelectedSourceFields.pattern_fit word).
 - exact(SRLISelectedSourceFields.SRLISelectedSourceFields.pattern_fit word).
 - exact(SRAISelectedSourceFields.SRAISelectedSourceFields.pattern_fit word).
 - exact(SLLIWSelectedSourceFields.SLLIWSelectedSourceFields.pattern_fit word).
 - exact(SRLIWSelectedSourceFields.SRLIWSelectedSourceFields.pattern_fit word).
 - exact(SRAIWSelectedSourceFields.SRAIWSelectedSourceFields.pattern_fit word).
Qed.
Theorem active_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. destruct op;move=>Active.
 - exact(proj1(ReferenceLUIInstructionFields.ReferenceLUIInstructionFields.active_instruction view Active)).
 - exact(proj1(ReferenceSLTISourceIndices.ReferenceSLTISourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSLTIUSourceIndices.ReferenceSLTIUSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSLLISourceIndices.ReferenceSLLISourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSRLISourceIndices.ReferenceSRLISourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSRAISourceIndices.ReferenceSRAISourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSLLIWUnblocked.ReferenceSLLIWUnblocked.active_instruction view Active)).
 - exact(proj1(ReferenceSRLIWUnblocked.ReferenceSRLIWUnblocked.active_instruction view Active)).
 - exact(proj1(ReferenceSRAIWUnblocked.ReferenceSRAIWUnblocked.active_instruction view Active)).
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma internal_fu op:pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49909%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3.
Proof. destruct op;move=>Pattern.
 - exact(proj2(CaptureFunction64Fault.CaptureFunction64Fault.complete_fields view(LUICaptureFunctionFields.LUICaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction2Fault.CaptureFunction2Fault.complete_fields view(SLTICaptureFunctionFields.SLTICaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction3Fault.CaptureFunction3Fault.complete_fields view(SLTIUCaptureFunctionFields.SLTIUCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction1Fault.CaptureFunction1Fault.complete_fields view(SLLICaptureFunctionFields.SLLICaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction5Fault.CaptureFunction5Fault.complete_fields view(SRLICaptureFunctionFields.SRLICaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction13Fault.CaptureFunction13Fault.complete_fields view(SRAICaptureFunctionFields.SRAICaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction33Fault.CaptureFunction33Fault.complete_fields view(SLLIWCaptureFunctionFields.SLLIWCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction37Fault.CaptureFunction37Fault.complete_fields view(SRLIWCaptureFunctionFields.SRLIWCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction45Fault.CaptureFunction45Fault.complete_fields view(SRAIWCaptureFunctionFields.SRAIWCaptureFunctionFields.base_fields view Pattern))).
Qed.
Theorem input_fu_clear op:pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0.
Proof.
 move=>Pattern Clear.
 have Raw:=internal_fu op Pattern.
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 rewrite Zero in Raw.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)Raw.
Qed.
End Actual.
Print Assumptions input_fu_clear.
End IMImmediateArithmeticCapture.
