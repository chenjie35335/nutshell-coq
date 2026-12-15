From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CEBreakCaptureValues DUTBreakCaptureValues DUTQueueFunctionDecoderRoute DUTFunctionPriorityLane0 DUTFUPriorityLane0.
Module CEBreakCaptureFunction.
Theorem actual_function_zero{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 move=>Guard. have Pattern:=CEBreakCaptureValues.CEBreakCaptureValues.class_pattern _ Guard.
 have[Function[Unit _]]:=CEBreakCaptureDecode.CEBreakCaptureDecode.base_fields view CEBreakCaptureDecode.CEBreakCaptureDecode.O.CEBREAK Pattern.
 have[TFunction _]:=DUTFunctionPriorityLane0.DUTFunctionPriorityLane0.field_50652 view.
 have[TUnit _]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_50655 view.
 have Output:=DUTBreakCaptureValues.DUTBreakCaptureValues.complete0 view(conj TFunction Function)(conj TUnit Unit).
 have Port:=DUTQueueFunctionDecoderRoute.DUTQueueFunctionDecoderRoute.queue_input_function view false.
 change(Store.acc 3346%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 48462%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Port.
 by rewrite Port Output.
Qed.
End CEBreakCaptureFunction.
