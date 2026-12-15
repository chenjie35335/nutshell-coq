From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMNormalFU3Actual CaptureIMCSRDefaultFunction MInstructionCaptureFUCause DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic ParameterizedRFTransitionCone.
Module DUTIMNormalFU3SystemInstruction.








Definition system_shape r:=
 if NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30276%num then(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r==ones 32)&&(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==from_N 32 115)
 else if NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30289%num then(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r==ones 32)&&(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==from_N 32 1048691)else true.
Lemma shapes:all system_shape NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_source_system{choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_nat 3 3 ->
 low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_N 32 115 \/
 low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=from_N 32 1048691.
Proof.
 move=>IM Frontend InputFU.
 have[_ CopyFU]:=NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.fault_copies view.
 have[FUType[FUSize FUExpr]]:=NutProof.DUTFUPriorityLane0.DUTFUPriorityLane0.field_49909 view.
 rewrite(NutProof.DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.low_from_size _ _ FUSize)/NutProof.DUTFUPriorityLane0.DUTFUPriorityLane0.value_49909 CopyFU in FUExpr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ FUSize)in InputFU.
 have Clear:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Frontend.
 rewrite Clear in FUExpr.
 have Normal:NutProof.DUTFUPriorityLane0.DUTFUPriorityLane0.value_50655(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 by rewrite -FUExpr InputFU.
 have[r[Member[System Pattern]]]:=DUTIMNormalFU3Actual.DUTIMNormalFU3Actual.normal_fu3_system view IM Normal.
 have Shape:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ shapes Member.
 unfold system_shape in Shape.
 case Call:(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30276%num)in Shape,System.
 - move/andP:Shape=>[/eqP Mask /eqP Literal].
   left. rewrite Mask Literal in Pattern.
   have And:andB(low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(ones 32)=low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { have Value:=andB1(low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))). by rewrite size_low in Value. }
   rewrite And in Pattern. exact(esym Pattern).
 - change((NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r==30289%num)=true)in System. rewrite System in Shape.
   move/andP:Shape=>[/eqP Mask /eqP Literal].
   right. rewrite Mask Literal in Pattern.
   have And:andB(low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(ones 32)=low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
   { have Value:=andB1(low 32(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))). by rewrite size_low in Value. }
   rewrite And in Pattern. exact(esym Pattern).
Qed.
End DUTIMNormalFU3SystemInstruction.
Print Assumptions DUTIMNormalFU3SystemInstruction.actual_source_system.
