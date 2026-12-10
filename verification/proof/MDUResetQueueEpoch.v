From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ActualFlatEdgeView ActualRegisterLane MDUResetFrontendFields MDUResetFrontendBindings MscratchWriteOwnerZero DUTQueuePacketOriginHistory DUTQueueCaptureValid DUTQueueIssueOrigin.
Module MDUResetQueueEpoch.
Definition cleared(origins:nat->DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.packet_origin):=
 forall position,position<4 ->origins position=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.Cleared.
Theorem actual_reset_clears {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)k origins:
 is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 cleared(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)origins).
Proof.
 move=>Reset.
 have Core:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection view 1297%num 2%num 1
 ltac:(apply MDUResetFrontendBindings.MDUResetFrontendBindings.pending;cbn[MDUResetFrontendBindings.MDUResetFrontendBindings.statements List.In];tauto)
 ltac:(apply MDUResetFrontendFields.MDUResetFrontendFields.field_type;cbn[MDUResetFrontendFields.MDUResetFrontendFields.fields List.In];tauto).
 have Raw:is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { destruct(is_zero(Store.acc 2%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))eqn:Zero;last reflexivity.
   have Fitted:=MscratchWriteOwnerZero.MscratchWriteOwnerZero.zero_fit(Fuint 1)_ Zero.
   rewrite -Core Reset in Fitted. discriminate Fitted. }
 move=>position Bound.
 by rewrite /DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance /QueuePacketWriteSemantics.QueuePacketWriteSemantics.select Raw.
Qed.
Theorem invalid_preserves_clear choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 Store.acc 2223%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 cleared origins ->
 cleared(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)origins).
Proof.
 move=>History Invalid Clear position Bound.
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.advance.
 destruct(QueuePacketWriteSemantics.QueuePacketWriteSemantics.select position(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view))eqn:Selected.
 - exact(Clear position Bound).
 - reflexivity.
 - have Capture:DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices k false(ActualRegisterLane.ActualRegisterLane.lane_store view).
   { exists previous,inputs,states,origins,view. split;first exact History. split;first reflexivity. exists position. exact(conj Bound Selected). }
   have Valid:=DUTQueueCaptureValid.DUTQueueCaptureValid.capture_valid choices k false _ Capture.
   rewrite Invalid in Valid. discriminate Valid.
 - have Capture:DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices k true(ActualRegisterLane.ActualRegisterLane.lane_store view).
   { exists previous,inputs,states,origins,view. split;first exact History. split;first reflexivity. exists position. exact(conj Bound Selected). }
   have Valid:=DUTQueueCaptureValid.DUTQueueCaptureValid.capture_valid choices k true _ Capture.
   rewrite Invalid in Valid. discriminate Valid.
Qed.
Theorem clear_disables_issue choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states):
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 cleared origins ->is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>History Clear. destruct(is_zero(Store.acc 8324%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))eqn:Issue;first reflexivity.
 have[id[second[source[At[Earlier Event]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices k previous inputs states origins view History Issue.
 have[state[Root[Pointers Invariant]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written _ _ _ _ History.
 have Equal:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view by rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root;inversion Root.
 subst state.
 change(DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts(ActualRegisterLane.ActualRegisterLane.lane_store view))in Pointers.
 have[Bound _]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Pointers.
 rewrite(Clear _ Bound)in At. discriminate At.
Qed.
Print Assumptions actual_reset_clears.
Print Assumptions invalid_preserves_clear.
Print Assumptions clear_disables_issue.
End MDUResetQueueEpoch.
