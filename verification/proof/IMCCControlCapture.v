From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require CControlCaptureDecode RVCGuardLow32 ReferenceFrontendCControlGuards MInstructionCaptureFUCause DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0.
Module IMCCControlCapture.
Definition operation:=CControlCaptureDecode.CControlCaptureDecode.O.operation.
Definition guard op:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ReferenceFrontendCControlGuards.ReferenceFrontendCControlGuards.reference_row(CControlCaptureDecode.CControlCaptureDecode.O.family op)).
Definition pattern:=CControlCaptureDecode.CControlCaptureDecode.O.pattern.
Lemma pattern_fit op word:pattern op(LoCircuit.LoCircuit.fit(Fuint 64)word)<->pattern op word.
Proof.
 unfold pattern,CControlCaptureDecode.CControlCaptureDecode.O.pattern.
 rewrite -(RVCGuardLow32.RVCGuardLow32.guard_low32(CControlCaptureDecode.CControlCaptureDecode.O.family op)(LoCircuit.LoCircuit.fit(Fuint 64)word))
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))RVCGuardLow32.RVCGuardLow32.guard_low32.
 reflexivity.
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
 { exact(proj1(proj2(CControlCaptureDecode.CControlCaptureDecode.base_fields view op Pattern))). }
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
End IMCCControlCapture.
