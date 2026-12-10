From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import EXFunctionPacketOrigin EXFunctionIssueWitness EXIssuePayloadHistory
 DUTQueuePayloadOriginIssue DUTQueuePayloadCaptureInput DUTQueueFUFunctionOriginIssue DUTQueueHistorySelectedOperands.
Module EXIssueOperandOrigin.
Theorem same_owner_payload_origin choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state, LoCircuit.LoCircuit.state_at [::] states = Some state ->
 forall id, EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens = Some id ->
 exists issue_store enqueue second source_store ex1 wb1 ex2 wb2,
 stores id = Some issue_store /\
 EXFunctionIssueWitness.EXFunctionIssueWitness.issue_event choices id issue_store /\
 enqueue < id /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source_store /\
 Store.acc (8378%num) issue_store = LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then 2999%num else 3388%num) source_store) /\
 Store.acc (7676%num) (LoCircuit.LoCircuit.current_values state) = LoCircuit.LoCircuit.fit (Fuint 39) (Store.acc (if second then 2997%num else 3387%num) source_store) /\
 Store.acc (7570%num) (LoCircuit.LoCircuit.current_values state) = LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (if second then 2891%num else 3333%num) source_store) /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue_store ex1 wb1 ex2 wb2 /\
 Store.acc (7574%num) (LoCircuit.LoCircuit.current_values state) = LoCircuit.LoCircuit.fit (Fuint 64) (DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue_store) /\
 Store.acc (7572%num) (LoCircuit.LoCircuit.current_values state) = LoCircuit.LoCircuit.fit (Fuint 64) (DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue_store).
Proof.
 intros History state Root id Slot.
 have [issue_store At]:=EXFunctionPacketOrigin.EXFunctionPacketOrigin.history_has_recorded_store choices k states tokens stores History id Slot.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have Event:=Witness id issue_store At. have Saved:=Event.
 destruct Event as [older [inputs [past [pastorigins [view [Past [Same Capture]]]]]]]. subst issue_store.
 have [enqueue [second [source_store [Source [Earlier [Enqueue Payload]]]]]]:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.issue_payload_capture choices id older inputs past pastorigins view Past Capture.
 have [position [Bound [Index [Word [Function FU]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices id older inputs past pastorigins view Past.
 have Tail:to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)) = position.
 { rewrite Index. exact (@to_nat_from_nat_bounded 2 position Bound). }
 rewrite Tail in Source. rewrite Source in Word.
 have InputPC:=DUTQueuePayloadCaptureInput.DUTQueuePayloadCaptureInput.actual_capture_input view 0 ltac:(cbn [DUTQueuePayloadSelectionBindings.DUTQueuePayloadSelectionBindings.fields iota List.In];tauto).
 have InputImm:=DUTQueuePayloadCaptureInput.DUTQueuePayloadCaptureInput.actual_capture_input view 1 ltac:(cbn [DUTQueuePayloadSelectionBindings.DUTQueuePayloadSelectionBindings.fields iota List.In];tauto).
 have PayloadPC:=Payload 0 (erefl true). have PayloadImm:=Payload 1 (erefl true).
 have Current:=EXIssuePayloadHistory.EXIssuePayloadHistory.same_issue_history_payload choices k states tokens stores History state Root.
 have PC:=Current 0 (erefl true) id Slot. have Imm:=Current 1 (erefl true) id Slot.
 have Left:=Current 2 (erefl true) id Slot. have Right:=Current 3 (erefl true) id Slot.
 rewrite At in PC Imm Left Right.
 cbn [EXIssuePayloadHistory.EXIssuePayloadHistory.sink EXIssuePayloadHistory.EXIssuePayloadHistory.source EXIssuePayloadHistory.EXIssuePayloadHistory.width EXFunctionHistory.EXFunctionHistory.field_value] in PC, Imm, Left, Right.
 have [ex1 [wb1 [ex2 [wb2 [Bits [SelectedLeft SelectedRight]]]]]]:=DUTQueueHistorySelectedOperands.DUTQueueHistorySelectedOperands.history_issue_selected_operands choices id older inputs past pastorigins view Past Capture.
 exists (ActualRegisterLane.ActualRegisterLane.lane_store view),enqueue,second,source_store,ex1,wb1,ex2,wb2.
 split; first exact At. split; first exact Saved. split; first exact Earlier. split; first exact Enqueue.
 rewrite Word PC Imm Left Right InputPC InputImm PayloadPC PayloadImm SelectedLeft SelectedRight.
 cbn [DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value DUTQueuePacketSelectionBindings.DUTQueuePacketSelectionBindings.width DUTQueuePacketWrite.DUTQueuePacketWrite.input0_field DUTQueuePacketWrite.DUTQueuePacketWrite.input1_field
 DUTQueuePayloadCaptureInput.DUTQueuePayloadCaptureInput.capture DUTQueuePayloadIssueBindings.DUTQueuePayloadIssueBindings.issue DUTQueuePayloadSelectionBindings.DUTQueuePayloadSelectionBindings.width DUTQueuePayloadWrite.DUTQueuePayloadWrite.input0_field DUTQueuePayloadWrite.DUTQueuePayloadWrite.input1_field].
 repeat rewrite ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
 split; first reflexivity. split; first reflexivity. split; first reflexivity.
 split; first exact Bits. split; reflexivity.
Qed.
Print Assumptions same_owner_payload_origin.
End EXIssueOperandOrigin.
