From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ActualFlatEdgeView ActualRegisterLane EXFunctionHistory EXFunctionHistoryRaw EXFunctionJointHistory EXFunctionPacketOrigin EXFunctionIssueWitness EXIssuePayloadHistory DUTQueuePayloadOriginIssue DUTQueueFUFunctionOriginIssue DUTQueueFunctionOriginIssue DUTQueuePacketIssue DUTQueueHistorySelectedOperands MscratchWDataBindings MscratchDataTypes ParameterizedRFTransitionCone.
Module CSRSourceOperandJoin.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env LoCircuit.LoCircuit.reg_ids.
Theorem same_source choices k states tokens stores previous inputs
 (current:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) id :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 exists issue_store enqueue second source_store ex2 wb2,
 stores id=Some issue_store /\ EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices id issue_store /\
 enqueue < id /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source_store /\
 Store.acc (7678%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state current))=
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then (2999%num) else (3388%num)) source_store) /\
 Store.acc (41539%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state current))=
 LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (if second then (2915%num) else (3346%num)) source_store) /\
 Store.acc (8102%num) issue_store=LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (if second then (2919%num) else (3348%num)) source_store) /\
 Store.acc (8088%num) issue_store=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then (2891%num) else (3333%num)) source_store) /\
 Store.acc (7572%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state current))=
 LoCircuit.LoCircuit.fit (Fuint 64) (DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue_store).
Proof.
 move=>History Slot.
 have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root current.
 have [issue_store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores History id Slot.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have Event:=Witness id issue_store At. have Saved:=Event.
 destruct Event as [older [issue_inputs [past [pastorigins [issue [Past [Same Capture]]]]]]]. subst issue_store.
 have [enqueue [second [source_store [Source [Earlier [Enqueue Payload]]]]]]:=
 DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.issue_payload_capture choices id older issue_inputs past pastorigins issue Past Capture.
 have [position [Bound [Index [Word [Function FU]]]]]:=
 DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices id older issue_inputs past pastorigins issue Past.
 have Tail:to_nat(Store.acc (312%num)(ActualRegisterLane.ActualRegisterLane.lane_store issue))=position.
 { rewrite Index. exact (@to_nat_from_nat_bounded 2 position Bound). }
 rewrite Tail in Source. rewrite Source in Word Function.
 change (Store.acc (8378%num) (ActualRegisterLane.ActualRegisterLane.lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then (2999%num) else (3388%num)) source_store)) in Word.
 change (Store.acc (8336%num) (ActualRegisterLane.ActualRegisterLane.lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (if second then (2915%num) else (3346%num)) source_store)) in Function.
 have [Packets _]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state choices id past pastorigins Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root issue).
 have Kind:=DUTQueuePacketIssue.DUTQueuePacketIssue.selected_issue_field issue 4 position
 ltac:(unfold DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.fields;cbn [iota List.In];tauto) Bound Index.
 rewrite (Packets position 4 Bound (Logic.eq_refl true)) Source in Kind.
 change (Store.acc (8102%num) (ActualRegisterLane.ActualRegisterLane.lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (if second then (2919%num) else (3348%num)) source_store))) in Kind.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Kind.
 have Immediate:=Payload 1 (Logic.eq_refl true).
 change (Store.acc (8088%num) (ActualRegisterLane.ActualRegisterLane.lane_store issue)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then (2891%num) else (3333%num)) source_store)) in Immediate.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [Instructions _]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ Root.
 have CurrentWord:=Instructions id Slot.
 rewrite (Projection id) At in CurrentWord. cbn [EXFunctionHistory.EXFunctionHistory.field_value] in CurrentWord.
 have [_ CurrentFunction]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices k states tokens stores History _ Root id Slot.
 rewrite At in CurrentFunction. cbn [EXFunctionHistory.EXFunctionHistory.field_value] in CurrentFunction.
 have CurrentPayload:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices k states tokens stores History _ Root.
 have Right:=CurrentPayload 3 (Logic.eq_refl true) id Slot.
 rewrite At in Right. cbn [EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width EXFunctionHistory.EXFunctionHistory.field_value] in Right.
 have [ex1 [wb1 [ex2 [wb2 [Bits [SelectedLeft SelectedRight]]]]]]:=
 DUTQueueHistorySelectedOperands.DUTQueueHistorySelectedOperands.history_issue_selected_operands choices id older issue_inputs past pastorigins issue Past Capture.
 have Alias:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection current (41539%num) (7966%num) 7
 ltac:(apply MscratchWDataBindings.MscratchWDataBindings.pending;unfold MscratchWDataBindings.MscratchWDataBindings.statements;do 28 right;left;reflexivity)
 (MscratchDataTypes.MscratchDataTypes.wire_type current (41539%num) (Fuint 7) ltac:(unfold MscratchDataTypes.MscratchDataTypes.wires;left;reflexivity)).
 exists (ActualRegisterLane.ActualRegisterLane.lane_store issue),enqueue,second,source_store,ex2,wb2.
 split;first exact At. split;first exact Saved. split;first exact Earlier. split;first exact Enqueue.
 split;first by rewrite CurrentWord Word ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 split;first by rewrite Alias CurrentFunction Function !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 split;first exact Kind. split;first exact Immediate.
 by rewrite Right SelectedRight.
Qed.
Print Assumptions same_source.
End CSRSourceOperandJoin.
