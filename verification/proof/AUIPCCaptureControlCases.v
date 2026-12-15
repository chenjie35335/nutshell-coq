From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require AUIPCCaptureFunctionFields CaptureFunction64Fault DUTDecoderFaultWriteMask CSRRegisterSourceKindRoute DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic.
Module AUIPCCaptureControlCases.



Theorem actual_controls {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 AUIPCInstructionClassDecode.AUIPCInstructionClassDecode.pattern(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 3346%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 7 64 else from_nat 7 0) /\
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=
 (if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then from_nat 3 0 else from_nat 3 3) /\
 (is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->Store.acc 3343%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false]).
Proof.
 move=>Pattern.
 have[Function FU]:=CaptureFunction64Fault.CaptureFunction64Fault.complete_fields view(AUIPCCaptureFunctionFields.AUIPCCaptureFunctionFields.base_fields view Pattern).
 split.
 - rewrite(CSRRegisterSourceKindRoute.CSRRegisterSourceKindRoute.fitted_input_function view false). exact Function.
 - split;last exact(DUTDecoderFaultWriteMask.DUTDecoderFaultWriteMask.fault_masks_first_capture view).
   rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
   have[_[Width _]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
   by rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)FU.
Qed.
End AUIPCCaptureControlCases.
