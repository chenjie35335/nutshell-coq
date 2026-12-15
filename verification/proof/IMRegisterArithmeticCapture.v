From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require SUBCaptureFunctionFields SUBSelectedSourceFields CaptureFunction8Fault ReferenceSUBSourceIndices SLTCaptureFunctionFields SLTSelectedSourceFields CaptureFunction2Fault ReferenceSLTSourceIndices SLTUCaptureFunctionFields SLTUSelectedSourceFields CaptureFunction3Fault ReferenceSLTUSourceIndices SLLCaptureFunctionFields SLLSelectedSourceFields CaptureFunction1Fault ReferenceSLLSourceIndices SRLCaptureFunctionFields SRLSelectedSourceFields CaptureFunction5Fault ReferenceSRLSourceIndices SRACaptureFunctionFields SRASelectedSourceFields CaptureFunction13Fault ReferenceSRASourceIndices SUBWCaptureFunctionFields SUBWSelectedSourceFields CaptureFunction40Fault ReferenceSUBWSourceIndices SLLWCaptureFunctionFields SLLWSelectedSourceFields CaptureFunction33Fault ReferenceSLLWSourceIndices SRLWCaptureFunctionFields SRLWSelectedSourceFields CaptureFunction37Fault ReferenceSRLWSourceIndices SRAWCaptureFunctionFields SRAWSelectedSourceFields CaptureFunction45Fault ReferenceSRAWSourceIndices.
From NutProof Require MInstructionCaptureFUCause DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0 ALUWritebackPipelineContracts.
Module IMRegisterArithmeticCapture.




Inductive operation:=OpSUB|OpSLT|OpSLTU|OpSLL|OpSRL|OpSRA|OpSUBW|OpSLLW|OpSRLW|OpSRAW.
Definition pattern op word:Prop:=match op with
|OpSUB=>SUBInstructionClassDecode.SUBInstructionClassDecode.pattern word
|OpSLT=>SLTInstructionClassDecode.SLTInstructionClassDecode.pattern word
|OpSLTU=>SLTUInstructionClassDecode.SLTUInstructionClassDecode.pattern word
|OpSLL=>SLLInstructionClassDecode.SLLInstructionClassDecode.pattern word
|OpSRL=>SRLInstructionClassDecode.SRLInstructionClassDecode.pattern word
|OpSRA=>SRAInstructionClassDecode.SRAInstructionClassDecode.pattern word
|OpSUBW=>SUBWInstructionClassDecode.SUBWInstructionClassDecode.pattern word
|OpSLLW=>SLLWInstructionClassDecode.SLLWInstructionClassDecode.pattern word
|OpSRLW=>SRLWInstructionClassDecode.SRLWInstructionClassDecode.pattern word
|OpSRAW=>SRAWInstructionClassDecode.SRAWInstructionClassDecode.pattern word
end.
Definition guard op:VarOrder.T:=match op with
|OpSUB=>33211%num
|OpSLT=>33754%num
|OpSLTU=>33676%num
|OpSLL=>29641%num
|OpSRL=>29563%num
|OpSRA=>29483%num
|OpSUBW=>29145%num
|OpSLLW=>29314%num
|OpSRLW=>29230%num
|OpSRAW=>29060%num
end.
Lemma pattern_fit op word:pattern op(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern op word.
Proof. destruct op.
 - exact(SUBSelectedSourceFields.SUBSelectedSourceFields.pattern_fit word).
 - exact(SLTSelectedSourceFields.SLTSelectedSourceFields.pattern_fit word).
 - exact(SLTUSelectedSourceFields.SLTUSelectedSourceFields.pattern_fit word).
 - exact(SLLSelectedSourceFields.SLLSelectedSourceFields.pattern_fit word).
 - exact(SRLSelectedSourceFields.SRLSelectedSourceFields.pattern_fit word).
 - exact(SRASelectedSourceFields.SRASelectedSourceFields.pattern_fit word).
 - exact(SUBWSelectedSourceFields.SUBWSelectedSourceFields.pattern_fit word).
 - exact(SLLWSelectedSourceFields.SLLWSelectedSourceFields.pattern_fit word).
 - exact(SRLWSelectedSourceFields.SRLWSelectedSourceFields.pattern_fit word).
 - exact(SRAWSelectedSourceFields.SRAWSelectedSourceFields.pattern_fit word).
Qed.
Theorem active_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. destruct op;move=>Active.
 - exact(proj1(ReferenceSUBSourceIndices.ReferenceSUBSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSLTSourceIndices.ReferenceSLTSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSLTUSourceIndices.ReferenceSLTUSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSLLSourceIndices.ReferenceSLLSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSRLSourceIndices.ReferenceSRLSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSRASourceIndices.ReferenceSRASourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSUBWSourceIndices.ReferenceSUBWSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSLLWSourceIndices.ReferenceSLLWSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSRLWSourceIndices.ReferenceSRLWSourceIndices.active_instruction view Active)).
 - exact(proj1(ReferenceSRAWSourceIndices.ReferenceSRAWSourceIndices.active_instruction view Active)).
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma internal_fu op:pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 49909%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3.
Proof. destruct op;move=>Pattern.
 - exact(proj2(CaptureFunction8Fault.CaptureFunction8Fault.complete_fields view(SUBCaptureFunctionFields.SUBCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction2Fault.CaptureFunction2Fault.complete_fields view(SLTCaptureFunctionFields.SLTCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction3Fault.CaptureFunction3Fault.complete_fields view(SLTUCaptureFunctionFields.SLTUCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction1Fault.CaptureFunction1Fault.complete_fields view(SLLCaptureFunctionFields.SLLCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction5Fault.CaptureFunction5Fault.complete_fields view(SRLCaptureFunctionFields.SRLCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction13Fault.CaptureFunction13Fault.complete_fields view(SRACaptureFunctionFields.SRACaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction40Fault.CaptureFunction40Fault.complete_fields view(SUBWCaptureFunctionFields.SUBWCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction33Fault.CaptureFunction33Fault.complete_fields view(SLLWCaptureFunctionFields.SLLWCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction37Fault.CaptureFunction37Fault.complete_fields view(SRLWCaptureFunctionFields.SRLWCaptureFunctionFields.base_fields view Pattern))).
 - exact(proj2(CaptureFunction45Fault.CaptureFunction45Fault.complete_fields view(SRAWCaptureFunctionFields.SRAWCaptureFunctionFields.base_fields view Pattern))).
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
End IMRegisterArithmeticCapture.
