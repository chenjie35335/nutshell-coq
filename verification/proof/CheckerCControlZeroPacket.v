From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CheckerBitwiseCompletePacket ReferenceDUTRVCBitwiseFunction DUTRVCBitwiseDestination CheckerBitwiseDestination CheckerBitwiseIssueFunction DUTQueueControlOriginIssue DUTQueueControlCaptureInput DUTBitwiseDestinationIndex DUTBitwiseDestinationPorts.
From NutProof Require CControlCaptureDestination CControlReferencePatterns RVCGuardLow32 IMCCControlCapture.
Module CheckerCControlZeroPacket.
Theorem same_owner_zero_destination choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)owner op:
 op<>CControlCaptureDecode.CControlCaptureDecode.O.CJALR ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue,stores owner=Some issue /\Store.acc 8332%num issue=zeros 5.
Proof.
 intros NoLink Slot Active.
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
 have[Valid Decode]:=CControlReferencePatterns.CControlReferencePatterns.active_instruction view op Active.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.decoded_pattern view op Active.
 rewrite Decode Instruction in Pattern.
 rewrite /IMCCControlCapture.IMCCControlCapture.pattern /CControlCaptureDecode.CControlCaptureDecode.O.pattern /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low RVCGuardLow32.RVCGuardLow32.guard_low32 in Pattern.
 change(is_true(IMCCControlCapture.IMCCControlCapture.pattern op(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))))in Pattern.
 apply(proj1(IMCCControlCapture.IMCCControlCapture.pattern_fit op _))in Pattern.
 have Destination:=CControlCaptureDestination.CControlCaptureDestination.actual_zero_destination source_view op NoLink Pattern.
 rewrite Destination in RD.
 exists issue_store. split;first exact At. rewrite RD. reflexivity.
Qed.
End CheckerCControlZeroPacket.
