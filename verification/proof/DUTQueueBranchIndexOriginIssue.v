From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import DUTQueueBranchIndexOrigin DUTQueueBranchIndexIssue DUTQueueIssueOrigin.
Module DUTQueueBranchIndexOriginIssue.
Lemma field_member field : field < 2 -> List.In field DUTQueueBranchIndexSelectionBindings.DUTQueueBranchIndexSelectionBindings.fields.
Proof.
 destruct field as [|[|field]]; cbn [DUTQueueBranchIndexSelectionBindings.DUTQueueBranchIndexSelectionBindings.fields iota List.In]; move=> Bound; try tauto; discriminate Bound.
Qed.
Theorem history_issue_payload choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) field :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins -> field < 2 ->
 Store.acc (DUTQueueBranchIndexIssueBindings.DUTQueueBranchIndexIssueBindings.issue field) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 DUTQueueBranchIndexOrigin.DUTQueueBranchIndexOrigin.field_value field (origins (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof.
 move=> History Field.
 have [state [Root [Pointers Inv]]]:=DUTQueueOriginWrittenHistory.DUTQueueOriginWrittenHistory.history_written _ _ _ _ History.
 have Equal : state=ActualFlatEdgeView.ActualFlatEdgeView.view_state view.
 { rewrite (ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. inversion Root. reflexivity. }
 subst state.
 have [TailBound TailEncoding]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ Pointers.
 have Corr:=DUTQueueBranchIndexOrigin.DUTQueueBranchIndexOrigin.same_packet_history_payload choices k states origins History (ActualFlatEdgeView.ActualFlatEdgeView.view_state view) (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Value:=DUTQueueBranchIndexIssue.DUTQueueBranchIndexIssue.selected_issue_field view field _ (field_member field Field) TailBound TailEncoding.
 rewrite Value (Corr _ field TailBound Field). unfold DUTQueueBranchIndexOrigin.DUTQueueBranchIndexOrigin.field_value.
 exact (ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent _ _).
Qed.
Theorem issue_payload_capture choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 is_zero (Store.acc (8324%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists id second source_store,
 origins (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)))=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket id second source_store /\
 id < k /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices id second source_store /\
 forall field, field < 2 ->
 Store.acc (DUTQueueBranchIndexIssueBindings.DUTQueueBranchIndexIssueBindings.issue field) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 LoCircuit.LoCircuit.fit (Fuint (DUTQueueBranchIndexSelectionBindings.DUTQueueBranchIndexSelectionBindings.width field))
 (Store.acc (if second then DUTQueueBranchIndexWrite.DUTQueueBranchIndexWrite.input1_field field else DUTQueueBranchIndexWrite.DUTQueueBranchIndexWrite.input0_field field) source_store).
Proof.
 move=> History Issue.
 have [id [second [source_store [Origin [Earlier Capture]]]]]:=
 DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices k previous inputs states origins view History Issue.
 exists id,second,source_store. split; first exact Origin. split; first exact Earlier. split; first exact Capture.
 move=> field Field.
 have Value:=history_issue_payload choices k previous inputs states origins view field History Field.
 rewrite Origin in Value. exact Value.
Qed.
Print Assumptions history_issue_payload.
Print Assumptions issue_payload_capture.
End DUTQueueBranchIndexOriginIssue.
