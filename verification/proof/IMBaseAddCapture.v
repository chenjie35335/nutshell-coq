From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ADDCaptureFunctionFromFU ADDICaptureFunctionFromFU ADDSelectedSourceFields ADDISelectedSourceFields ReferenceADDSourceIndices ReferenceADDIInstructionFields MInstructionCaptureFUCause DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0.
Module IMBaseAddCapture.




Inductive operation:=OpADD|OpADDI.
Definition pattern op word:Prop:=match op with OpADD=>ADDInstructionClassDecode.ADDInstructionClassDecode.pattern word|OpADDI=>ADDIInstructionClassDecode.ADDIInstructionClassDecode.pattern word end.
Definition guard op:VarOrder.T:=match op with OpADD=>33834%num|OpADDI=>34651%num end.
Lemma pattern_fit op word:pattern op(firrtl.LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern op word.
Proof. destruct op;[exact(ADDSelectedSourceFields.ADDSelectedSourceFields.pattern_fit word)|exact(ADDISelectedSourceFields.ADDISelectedSourceFields.pattern_fit word)]. Qed.
Theorem active_fields {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. destruct op;move=>Selected.
 - exact(proj1(ReferenceADDSourceIndices.ReferenceADDSourceIndices.active_instruction view Selected)).
 - exact(ReferenceADDIInstructionFields.ReferenceADDIInstructionFields.valid_instruction view Selected).
Qed.
Theorem input_fu_clear {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 0.
Proof.
 move=>Pattern Clear.
 have Raw:Store.acc 49909%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3.
 { destruct op;[exact(proj2(ADDCaptureFunctionFromFU.ADDCaptureFunctionFromFU.complete_fields view Pattern))|exact(proj2(ADDICaptureFunctionFromFU.ADDICaptureFunctionFromFU.complete_fields view Pattern))]. }
 have Zero:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Clear.
 rewrite Zero in Raw.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)Raw.
Qed.
End IMBaseAddCapture.
