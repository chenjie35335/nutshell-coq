From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MInstructionFaultWBHold MInstructionFaultWriteIntent MInstructionReferenceFUCause ReferenceMInstructionThreeViews EXFunctionPacketOrigin EXWriteEnableHistory CheckerBitwiseCompletePacket CheckerPastWritebackDirectBefore CheckerBitwiseWritebackDestination.
Module MInstructionFU3WriteDisabled.







Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.
Theorem same_history_fu3_raw_disabled choices k states tokens stores previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner op:
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 7678%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 3 ->
 exists enqueue source,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\is_zero(Store.acc 50659%num source)=false /\
 Store.acc 7963%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>History Slot Pattern EXThree.
 have[issue At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store _ _ _ _ _ History owner Slot.
 have[enqueue[source[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.recorded_fields _ _ _ _ _ History owner issue At.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection _ _ _ _ _ History.
 have[Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence _ _ _ _ _ Words _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have CurrentWord:=Instructions owner Slot. rewrite(Projection owner)At in CurrentWord.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in CurrentWord.
 rewrite CurrentWord Word NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Pattern.
 apply(proj1(MInstructionSourceFields.MInstructionSourceFields.pattern_fit op _))in Pattern.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have PacketFU:Store.acc 8337%num issue=
 (if is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))then from_nat 3 2 else from_nat 3 3).
 { by rewrite FU(NutProof.MInstructionCaptureFUCause.MInstructionCaptureFUCause.capture_input_fu capture op Pattern). }
 have EXFU:=EXFunctionFUHistory.EXFunctionFUHistory.same_issue_history_fu _ _ _ _ _ History _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in EXFU. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXFU.
 rewrite PacketFU EXThree in EXFU.
 have Fault:is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture))=false.
 { case Clear:(is_zero(Store.acc 50659%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)))in EXFU;last exact Clear. discriminate EXFU. }
 have Enable:=DUTDecoderFaultWriteMask.DUTDecoderFaultWriteMask.fault_masks_first_capture capture Fault.
 rewrite Enable in WEN.
 have EXWEN:=EXWriteEnableHistory.EXWriteEnableHistory.same_issue_history_write_enable choices k states tokens stores History(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite At in EXWEN. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in EXWEN.
 rewrite WEN in EXWEN.
 exists enqueue,(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture).
 exact(conj Earlier(conj Saved(conj Pattern(conj Fault EXWEN)))).
Qed.
Theorem selected_fu3_wb_disabled choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op owner:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner ->
 is_zero(Store.acc(NutProof.ReferenceMInstructionFields.ReferenceMInstructionFields.guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 7879%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 3 3 ->
 exists enqueue source,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 NutProof.MInstructionFamilyDecode.MInstructionFamilyDecode.pattern op(Store.acc 3388%num source) /\is_zero(Store.acc 50659%num source)=false /\
 Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false].
Proof.
 move=>Evaluate Slot Active WBThree.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have[cycle[previous[a0[t0[a1[slots[origin[ex_view[mid_view[EvalMiddle[SameBefore[Cycle[Past[EXSlot[Preserve[MidHistory[WBSlot[CurrentWB IgnoredALUData]]]]]]]]]]]]]]]]]]:=CheckerPastWritebackDirectBefore.CheckerPastWritebackDirectBefore.checker_writeback_direct_before choices k older i0 s0 i1 s1 tokens stores History before after owner Evaluate Slot.
 subst k.
 have Pattern:=ReferenceMInstructionThreeViews.ReferenceMInstructionThreeViews.selected_three_view_pattern choices _ _ _ _ _ _ _ _ _ _ ex_view mid_view after op Active.
 have Capturing:=CheckerBitwiseWritebackDestination.CheckerBitwiseWritebackDestination.wb_capture_active _ _ _ _ WBSlot.
 have[CapturedFU[_ Payload]]:=WBUControlFields.WBUControlFields.control_fields_two_views choices(LoFormalExpr.LoFormalExpr.Cycle cycle)(LoFormalExpr.LoFormalExpr.Cycle cycle.+1)previous a0 t0 a1 s0 ex_view mid_view Capturing.
 have SameStore:NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before=NutProof.ActualRegisterLane.ActualRegisterLane.lane_store mid_view by unfold NutProof.ActualRegisterLane.ActualRegisterLane.lane_store;rewrite SameBefore.
 have Width:size(Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view))=3 by rewrite DUTIssueControlContract.DUTIssueControlContract.observed_fu NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 3 _ Width)in CapturedFU.
 have EXThree:Store.acc 7967%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store ex_view)=from_nat 3 3 by rewrite -CapturedFU -SameStore.
 have[enqueue[source[Earlier[Capture[Raw[Fault Disabled]]]]]]:=same_history_fu3_raw_disabled choices cycle t0 slots origin previous a0 ex_view owner op Past EXSlot Pattern EXThree.
 have Effective:=MInstructionFaultWBHold.MInstructionFaultWBHold.ex_raw_disabled ex_view Disabled.
 have WB:Store.acc 7875%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] by rewrite SameStore Payload Effective.
 have Qualified:Store.acc 8029%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] by rewrite(EffectiveWriteIntent.EffectiveWriteIntent.wb_qualified_write before)WB.
 exists enqueue,source. exact(conj Earlier(conj Capture(conj Raw(conj Fault Qualified)))).
Qed.
End MInstructionFU3WriteDisabled.
