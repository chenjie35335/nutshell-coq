From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require DUTIMNormalFU3Actual CaptureIMCSRDefaultFunction MInstructionCaptureFUCause DUTBitwiseFunctionSelection DUTQueueFUDecoderRoute DUTDecoderLSUNonAtomic ParameterizedRFTransitionCone.
Module DUTIMNormalFU3SystemInstruction.
Module Q:=DUTIMNormalFU3Tables.DUTIMNormalFU3Tables.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module S:=DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.
Module U:=DUTFUPriorityLane0.DUTFUPriorityLane0.
Definition system_shape r:=
 if Q.RB.class_id r==30276%num then(Q.R.mask32 r==ones 32)&&(Q.R.literal32 r==from_N 32 115)
 else if Q.RB.class_id r==30289%num then(Q.R.mask32 r==ones 32)&&(Q.R.literal32 r==from_N 32 1048691)else true.
Lemma shapes:all system_shape Q.G.im_rows=true.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_source_system{choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 D.im_word(Store.acc 3388%num(A.lane_store view)) ->
 MInstructionCaptureFUCause.MInstructionCaptureFUCause.frontend_clear(A.lane_store view) ->
 C.fit(Fuint 3)(Store.acc 3347%num(A.lane_store view))=from_nat 3 3 ->
 low 32(Store.acc 3388%num(A.lane_store view))=from_N 32 115 \/
 low 32(Store.acc 3388%num(A.lane_store view))=from_N 32 1048691.
Proof.
 move=>IM Frontend InputFU.
 have[_ CopyFU]:=S.fault_copies view.
 have[FUType[FUSize FUExpr]]:=U.field_49909 view.
 rewrite(S.low_from_size _ _ FUSize)/U.value_49909 CopyFU in FUExpr.
 rewrite(DUTQueueFUDecoderRoute.DUTQueueFUDecoderRoute.queue_input_function view false)
 (DUTDecoderLSUNonAtomic.DUTDecoderLSUNonAtomic.fu_port_source view false)!P.fit_idempotent(P.fit_at_width 3 _ FUSize)in InputFU.
 have Clear:=proj2(MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_clear_iff view)Frontend.
 rewrite Clear in FUExpr.
 have Normal:U.value_50655(A.lane_store view)=from_nat 3 3 by rewrite -FUExpr InputFU.
 have[r[Member[System Pattern]]]:=DUTIMNormalFU3Actual.DUTIMNormalFU3Actual.normal_fu3_system view IM Normal.
 have Shape:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ shapes Member.
 unfold system_shape in Shape.
 case Call:(Q.RB.class_id r==30276%num)in Shape,System.
 - move/andP:Shape=>[/eqP Mask /eqP Literal].
   left. rewrite Mask Literal in Pattern.
   have And:andB(low 32(Store.acc 3388%num(A.lane_store view)))(ones 32)=low 32(Store.acc 3388%num(A.lane_store view)).
   { have Value:=andB1(low 32(Store.acc 3388%num(A.lane_store view))). by rewrite size_low in Value. }
   rewrite And in Pattern. exact(esym Pattern).
 - change((Q.RB.class_id r==30289%num)=true)in System. rewrite System in Shape.
   move/andP:Shape=>[/eqP Mask /eqP Literal].
   right. rewrite Mask Literal in Pattern.
   have And:andB(low 32(Store.acc 3388%num(A.lane_store view)))(ones 32)=low 32(Store.acc 3388%num(A.lane_store view)).
   { have Value:=andB1(low 32(Store.acc 3388%num(A.lane_store view))). by rewrite size_low in Value. }
   rewrite And in Pattern. exact(esym Pattern).
Qed.
End DUTIMNormalFU3SystemInstruction.
Print Assumptions DUTIMNormalFU3SystemInstruction.actual_source_system.
