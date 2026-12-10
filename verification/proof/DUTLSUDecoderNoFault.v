From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic DUTFUPriorityLane0 DUTBitwiseFunctionSelection ALUWritebackPipelineContracts ParameterizedRFTransitionCone.
Module DUTLSUDecoderNoFault.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem lsu_input_no_fault:
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 1 ->
 is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=> FU.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)(DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in FU.
 have[_[_ Actual]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view. rewrite Actual in FU.
 have[_ Same]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 unfold DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 in FU.
 rewrite Same in FU. case Fault:(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in FU;first exact Fault. discriminate FU.
Qed.
End Actual.
Print Assumptions lsu_input_no_fault.
End DUTLSUDecoderNoFault.
