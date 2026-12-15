From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CheckerBitwiseCompletePacket ReferenceDUTRVCBitwiseFunction DUTRVCBitwiseDestination CheckerBitwiseDestination CheckerBitwiseIssueFunction DUTQueueControlOriginIssue DUTQueueControlCaptureInput DUTBitwiseDestinationIndex DUTBitwiseDestinationPorts.
From NutProof Require ReferenceCNOPSourceFields ReferenceCSUBGuardExclusion CNOPRawSourceFields CNOPCaptureDestination ReferenceCNOPGuardExclusion CNOPInstructionClassDecode.
Module CheckerCNOPPacket.
Theorem same_owner_zero_destination choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner:
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc 25087%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue,stores owner=Some issue /\Store.acc 8332%num issue=zeros 5.
Proof.
 intros Slot Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue[source_store[Earlier[Capture[Word[RD[WEN[Function FU]]]]]]]]:=CheckerBitwiseCompletePacket.CheckerBitwiseCompletePacket.recorded_fields choices k states tokens stores History owner issue_store At.
 have [words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[source_view[Prefix[Same Captured]]]]]]]. subst source_store.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))in Instruction.
 have[Valid Decode]:=ReferenceCNOPSourceFields.ReferenceCNOPSourceFields.active_instruction view Active.
 have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087 view ReferenceCNOPGuardExclusion.ReferenceCNOPGuardExclusion.selected_member Active.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low source_view)in Match.
 have RawPattern:=ReferenceCNOPSourceFields.ReferenceCNOPSourceFields.pattern_from_low_match _ Match.
 have Pattern:CNOPInstructionClassDecode.CNOPInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view). exact(proj2(CNOPRawSourceFields.CNOPRawSourceFields.pattern_fit _)RawPattern). }
 have Destination:=CNOPCaptureDestination.CNOPCaptureDestination.actual_destination source_view Pattern.
 rewrite Destination in RD.
 exists issue_store. split;first exact At. rewrite RD. reflexivity.
Qed.
End CheckerCNOPPacket.
