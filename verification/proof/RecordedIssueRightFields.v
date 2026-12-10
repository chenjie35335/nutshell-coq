From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionPacketOrigin EXFunctionIssueWitness EXFunctionHistoryRaw EXFunctionJointHistory DUTQueuePayloadOriginIssue DUTQueueFUFunctionOriginIssue DUTQueueFunctionOriginIssue DUTQueueOriginInstructionIndices DUTDecodedInstructionSources DUTRawSourceKinds MscratchDataTypes MscratchWDataBindings ParameterizedRFTransitionCone.
(* Generic right-source capture transport; no CSR opcode premise. *)
Module RecordedIssueRightFields.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env.
Lemma actual_captured_fields choices k previous inputs states origins
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states)
 position enqueue second source :
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.origin_history choices k states origins ->
 position < 4 ->
 Store.acc 312%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 position ->
 origins position=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue second source ->
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source ->
 Store.acc 8102%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=[::DUTRawSourceKinds.DUTRawSourceKinds.kind2 second source] /\
 Store.acc 8098%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second source.
Proof.
 intros History Bound Index At Capture.
 have [Packets _]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state choices k states origins History _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Kind:=DUTQueuePacketIssue.DUTQueuePacketIssue.selected_issue_field view 4 position
 ltac:(unfold DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields;cbn [iota List.In];tauto) Bound Index.
 rewrite (Packets position 4 Bound (erefl true)) At in Kind.
 change (Store.acc 8102%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (DUTRawSourceKinds.DUTRawSourceKinds.input2 second) source))) in Kind.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Kind.
 have Input:=DUTQueuePacketIssue.DUTQueuePacketIssue.selected_issue_field view 2 position
 ltac:(unfold DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields;cbn [iota List.In];tauto) Bound Index.
 rewrite (Packets position 2 Bound (erefl true)) At in Input.
 have [_ Left]:=DUTQueueOriginInstructionIndices.DUTQueueOriginInstructionIndices.history_read_indices choices k states origins History position Bound.
 rewrite At in Left. rewrite Left in Input.
 change (Store.acc 8098%num (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 5) (DUTInstructionReadIndices.DUTInstructionReadIndices.selected2 second source)) in Input.
 destruct Capture as [older [samples [past [prior [capture [Prefix [Same [slot [Slot Event]]]]]]]]]. subst source.
 have [_ Kind1]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture second.
 have [_ Selection]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selection_transport capture second.
 rewrite Kind1 in Kind. rewrite Selection in Input.
 split; first exact Kind.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 in Input |- *.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Input. exact Input.
Qed.
Theorem same_history_captured_source choices k states tokens stores previous inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) owner :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->
 exists issue_store enqueue second source,
 stores owner=Some issue_store /\
 EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices owner issue_store /\
 enqueue < owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source /\
 Store.acc 7678%num (ActualRegisterLane.ActualRegisterLane.lane_store current)=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then 2999%num else 3388%num) source) /\
 Store.acc 41539%num (ActualRegisterLane.ActualRegisterLane.lane_store current)=
 LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (if second then 2915%num else 3346%num) source) /\
 Store.acc 8102%num issue_store=[::DUTRawSourceKinds.DUTRawSourceKinds.kind2 second source] /\
 Store.acc 8098%num issue_store=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second source.
Proof.
 intros History Slot.
 have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root current.
 have [issue_store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores History owner Slot.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have Event:=Witness owner issue_store At. have Saved:=Event.
 destruct Event as [older [issue_inputs [past [pastorigins [issue [Past [Same Capture]]]]]]]. subst issue_store.
 have [enqueue [second [source [Source [Earlier [Enqueue Payload]]]]]]:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.issue_payload_capture choices owner older issue_inputs past pastorigins issue Past Capture.
 have [position [Bound [Index [Word [Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices owner older issue_inputs past pastorigins issue Past.
 have Tail:to_nat(Store.acc 312%num (ActualRegisterLane.ActualRegisterLane.lane_store issue))=position.
 { rewrite Index. exact (@to_nat_from_nat_bounded 2 position Bound). }
 rewrite Tail in Source. rewrite Source in Word Function.
 change (Store.acc 8378%num (ActualRegisterLane.ActualRegisterLane.lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then 2999%num else 3388%num) source)) in Word.
 change (Store.acc 8336%num (ActualRegisterLane.ActualRegisterLane.lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (if second then 2915%num else 3346%num) source)) in Function.
 have [Kind Left]:=actual_captured_fields choices owner older issue_inputs past pastorigins issue position enqueue second source Past Bound Index Source Enqueue.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ Root.
 have CurrentWord:=Instructions owner Slot. rewrite (Projection owner) At in CurrentWord. cbn [EXFunctionHistory.EXFunctionHistory.field_value] in CurrentWord.
 have [_ CurrentFunction]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices k states tokens stores History _ Root owner Slot.
 rewrite At in CurrentFunction. cbn [EXFunctionHistory.EXFunctionHistory.field_value] in CurrentFunction.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection current 41539%num 7966%num 7
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;unfold MscratchWDataBindings.MscratchWDataBindings.statements;do 28 right;left;reflexivity)
 (MscratchDataTypes.MscratchDataTypes.wire_type current 41539%num (Fuint 7) ltac:(unfold MscratchDataTypes.MscratchDataTypes.wires;left;reflexivity)).
 exists (ActualRegisterLane.ActualRegisterLane.lane_store issue),enqueue,second,source.
 split;first exact At. split;first exact Saved. split;first exact Earlier. split;first exact Enqueue.
 split;first by rewrite CurrentWord Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 split;first by rewrite Alias CurrentFunction Function !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact (conj Kind Left).
Qed.
Print Assumptions actual_captured_fields.
Print Assumptions same_history_captured_source.
End RecordedIssueRightFields.
