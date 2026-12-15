From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CSUBWCaptureFunctionFields CADDWCaptureFunctionFields MInstructionCaptureFUCause DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0.
Module IMCCWordArithmeticCapture.
Inductive operation:=CSubw|CAddw.
Definition guard op:VarOrder.T:=match op with CSubw=>23511%num|CAddw=>23665%num end.
Definition pattern op word:Prop:=match op with CSubw=>CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.pattern word|CAddw=>CADDWInstructionClassDecode.CADDWInstructionClassDecode.pattern word end.
Lemma pattern_fit op word:pattern op(LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern op word.
Proof.
 destruct op;unfold pattern,CSUBWInstructionClassDecode.CSUBWInstructionClassDecode.pattern,CADDWInstructionClassDecode.CADDWInstructionClassDecode.pattern;
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !DecoderMaskProjection.DecoderMaskProjection.low_andB(low_low _ (leqnn 64));reflexivity.
Qed.
Section Actual.
Context{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem input_fu_clear op:
 pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0.
Proof.
 move=>Pattern Clear.
 have Base:Store.acc 50655%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0.
 { destruct op;first exact(proj2(CSUBWCaptureFunctionFields.CSUBWCaptureFunctionFields.base_fields view Pattern)).
   exact(proj2(CADDWCaptureFunctionFields.CADDWCaptureFunctionFields.base_fields view Pattern)). }
 have [_ Copy]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have [_[BaseSize BaseExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 have [_[Size Expr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ BaseSize)Base in BaseExpr.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ Size)/DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 Copy Zero -BaseExpr in Expr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent Expr.
 reflexivity.
Qed.
End Actual.
End IMCCWordArithmeticCapture.
