From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMInstructionDomain CaptureIMCSRDefaultFunction CSRPortInactiveControl CSRSoftwareWriteBaseZero EXControlInputOrigin EXTokenHistoryValidity EXFunctionHistoryRaw DUTQueueNoSecondCapture MscratchWDataBindings MscratchDataTypes ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module DUTIMCSRNonwrite.
Lemma same_owner_fu3_zero choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0.
Proof.
 move=>History Slot IM Unit.
 have[enqueue[second[source[Earlier[Capture[Word[Function0[Function1[FU[RD WEN]]]]]]]]]]:=EXControlInputOrigin.EXControlInputOrigin.actual_ex_input_origin choices k states tokens stores History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Capture. subst second.
 have SourceIM:NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 3388%num source).
 { move:IM. rewrite Word NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_fit64. exact(fun X=>X). }
 have InputFU:firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num source)=from_nat 3 3 by rewrite -FU Unit.
 destruct Capture as[older[samples[past[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have Zero:=CaptureIMCSRDefaultFunction.CaptureIMCSRDefaultFunction.actual_capture_fu3_zero capture SourceIM InputFU.
 have Alias:=NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 41539%num 7966%num 7
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;unfold MscratchWDataBindings.MscratchWDataBindings.statements;do 28 right;left;reflexivity)
 (MscratchDataTypes.MscratchDataTypes.wire_type view 41539%num(Fuint 7)ltac:(cbn[MscratchDataTypes.MscratchDataTypes.wires List.In];tauto)).
 by rewrite Alias Function1 NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Zero.
Qed.
Theorem actual_nonwrite choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 (is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 (is_zero(Store.acc 41543%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true \/Store.acc 41539%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 0).
Proof.
 move=>History ValidIM.
 case Valid:(is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - left. exact(CSRPortInactiveControl.CSRPortInactiveControl.invalid_ex view Valid).
 - case Unit:(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)==from_nat 3 3).
   + right. move/eqP:Unit=>Unit.
     have[EX _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
      (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History)_(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
     rewrite /NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in EX.
     case Slot:(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens)=>[owner|]in EX;last discriminate EX.
     exact(same_owner_fu3_zero choices k states tokens stores previous inputs view owner History Slot(ValidIM Valid)Unit).
   + left. apply(CSRPortInactiveControl.CSRPortInactiveControl.non_csr_fu view).
     move=>Equal. rewrite Equal eqxx in Unit. discriminate Unit.
Qed.
Theorem actual_software_base_clear choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 NutProof.EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 (is_zero(Store.acc 8009%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc 43804%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>History IM. exact(CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path view(actual_nonwrite choices k states tokens stores previous inputs view History IM)).
Qed.
Print Assumptions actual_software_base_clear.
End DUTIMCSRNonwrite.
