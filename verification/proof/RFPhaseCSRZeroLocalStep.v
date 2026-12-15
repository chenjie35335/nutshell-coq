From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require CSRControlPacket CSRReferenceDestination CheckerCSRReferenceEffect CSRRegisterSourceKindDecode RFPhaseCorrespondence ActualReferenceReset WBDestinationHistory WBIssueStoreOrigin.
Module RFPhaseCSRZeroLocalStep.
Import ReferenceRFActiveEffect.ReferenceRFActiveEffect.



Lemma lane_zero_excluded p:List.In p DUTRFSharedMetadata.DUTRFSharedMetadata.lanes ->
 (from_nat 5 0==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p))=false /\
 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==0)=false.
Proof.
 move=>Member.
 have Check:all(fun p=> ~~(from_nat 5 0==from_nat 5(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p)) && ~~(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p==0))DUTRFSharedMetadata.DUTRFSharedMetadata.lanes=true by vm_compute.
 have /andP[A B]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Check Member.
 exact(conj(negbTE A)(negbTE B)).
Qed.
Theorem zero_step choices k older i0 s0 i1 s1 tokens stores events
 (Ledger:ledger_history choices k s0 tokens stores events)
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1)op:
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1[::NutCoreModel.lo_module_0]0%num[::]s0 i1 false=Some s1 ->
 List.In op CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.operations ->
 CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=true ->
 Store.acc 15936%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 5 0 ->
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)) ->
 RFPhaseCorrespondence.RFPhaseCorrespondence.state_relation(ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
Proof.
 move=>Evaluate Class Pattern Reset ZeroRD IH.
 have History:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k s0 tokens stores events Ledger.
 have Later:=ledger_next choices k older i0 s0 i1 s1 tokens stores events before after Ledger Evaluate.
 have CurrentHistory:=ReferenceRFEventReads.ReferenceRFEventReads.ledger_origin choices k.+1 s1 _ _ _ Later.
 have[Valid[Unblocked Decoded]]:=CSRReferenceDestination.CSRReferenceDestination.active_instruction after op Class Pattern.
 have RawPattern:CSRRegisterSourceKindDecode.CSRRegisterSourceKindDecode.pattern op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) by rewrite -Decoded.
 have[_[_ Slots]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k.+1 s1 _(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k.+1 s1 _ _ CurrentHistory)_(ActualFlatEdgeView.ActualFlatEdgeView.view_root after).
 have Owner:exists owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens)=Some owner.
 { case Slot:(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store before)tokens))=>[owner|];first by exists owner.
   rewrite Slot /EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied /EXWBCheckerTokenStep.EXWBCheckerTokenStep.active Valid in Slots. discriminate Slots. }
 destruct Owner as[owner Slot].
 have[_ CheckerReset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ before.
 have Clear:is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true.
 { have Gate:=Slot. change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Gate.
   rewrite CheckerReset in Gate. destruct(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));first reflexivity. discriminate Gate. }
 have WBOwner:EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens=Some owner.
 { have Gate:=Slot. change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store before))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token tokens else None)=Some owner)in Gate.
   by rewrite CheckerReset Clear in Gate. }
 have[issue At]:=WBIssueStoreOrigin.WBIssueStoreOrigin.wb_has_recorded_issue_store choices k s0 tokens stores History owner WBOwner.
 have[last[_[_[BoundWB _]]]]:=EXWBCheckerOrderedHistory.EXWBCheckerOrderedHistory.token_history_has_order choices k s0 tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k s0 tokens stores History).
 have CurrentAt:EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some issue.
 { rewrite(EXFunctionHistory.EXFunctionHistory.record_issue_old k _ stores _ owner BoundWB WBOwner). exact At. }
 have[recorded[enqueue[source[Recorded[Earlier[Capture[Word[RD WEN]]]]]]]]:=CSRControlPacket.CSRControlPacket.same_owner_destination choices k.+1 s1 _ _ CurrentHistory after owner op Slot Class RawPattern.
 change(EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store before)stores owner=Some recorded)in Recorded.
 rewrite CurrentAt in Recorded. injection Recorded as Equal. subst recorded.
 have ReferenceRD:=CSRReferenceDestination.CSRReferenceDestination.actual_field after op Class Pattern.
 have RecordedZero:Store.acc 8332%num issue=zeros 5.
 { rewrite RD -ReferenceRD ZeroRD. destruct(is_zero(Store.acc 50659%num source));reflexivity. }
 have Destination:=WBDestinationHistory.WBDestinationHistory.same_issue_history_destination choices k s0 tokens stores History(ActualFlatEdgeView.ActualFlatEdgeView.view_state before)(ActualFlatEdgeView.ActualFlatEdgeView.view_root before)owner WBOwner.
 rewrite At in Destination. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Destination.
 have WBZero:Store.acc 8027%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=zeros 5 by rewrite Destination RecordedZero.
 have Previous:=IH Clear.
 have Ref:=CheckerCSRReferenceEffect.CheckerCSRReferenceEffect.same_owner_reference_effect choices k.+1 s1 _ _ CurrentHistory s0 i1 after owner op Slot Class Pattern.
 destruct Ref as[refissue[RefAt[RefEarlier[RefInstruction Updates]]]].
 move=>p d DMember RMember Index.
 have[NoMatch Nonzero]:=lane_zero_excluded p DMember.
 have Update:=Updates d RMember.
 unfold CheckerCSRReferenceEffect.CheckerCSRReferenceEffect.update in Update.
 rewrite(ActualReferenceReset.ActualReferenceReset.reference_reset_equal after)Reset -Index ZeroRD /= Nonzero andbF in Update.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after(lane_member d RMember).
 have Old:=Previous p d DMember RMember Index.
 rewrite Update(DUTRFSharedRegisterView.DUTRFSharedRegisterView.lane_current_two_views p choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 before after DMember)(RFPendingEffect.RFPendingEffect.actual_next p before DMember).
 have PhysicalReset:=ActualReferenceReset.ActualReferenceReset.physical_reset_equal before.
 unfold DUTRFSharedMetadata.DUTRFSharedMetadata.lanes in DMember.
 apply List.in_map_iff in DMember as[iw[Same Member]]. subst p. destruct iw.
 unfold RFPendingEffect.RFPendingEffect.next_value. cbn[ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_reset ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_enable ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_write_data].
 rewrite PhysicalReset Clear WBZero NoMatch.
 case:(is_zero(Store.acc 8029%num(ActualRegisterLane.ActualRegisterLane.lane_store before)));by rewrite Old -Carry !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
Qed.
Print Assumptions zero_step.
End RFPhaseCSRZeroLocalStep.
