From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMCLegalCompressedNormalFU DUTIMNormalFU3SystemInstruction DUTIMNormalFU3Actual CaptureIMCSRDefaultFunction MInstructionCaptureFUCause DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic ParameterizedRFTransitionCone.
Module DUTIMCLegalNormalFU3SystemInstruction.
Theorem actual_source_system{choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 3 ->
 low 32(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_N 32 115 \/
 low 32(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=from_N 32 1048691 \/
 RVCInstructionPatterns.RVCInstructionPatterns.class_guard 28(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>[IM|Compressed] Frontend InputFU.
 - have Result:=DUTIMNormalFU3SystemInstruction.DUTIMNormalFU3SystemInstruction.actual_source_system view IM Frontend InputFU.
   destruct Result as[A|B];[left;exact A|right;left;exact B].
 - have Cases:=DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.c_word_cases _ Compressed.
   destruct Cases as[Ordinary|Break];last by right;right;exact Break.
   exfalso.
 have[_ CopyFU]:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have[FUType[FUSize FUExpr]]:=DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FUSize)/DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 CopyFU in FUExpr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ FUSize)in InputFU.
 have Clear:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Frontend.
 rewrite Clear in FUExpr.
 have Normal:DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 by rewrite -FUExpr InputFU.
 exact(DUTIMCLegalCompressedNormalFU.DUTIMCLegalCompressedNormalFU.actual_not_fu3 view Ordinary Normal).
Qed.
End DUTIMCLegalNormalFU3SystemInstruction.
