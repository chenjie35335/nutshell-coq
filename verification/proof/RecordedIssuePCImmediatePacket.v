From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTQueueFunctionOrigin DUTQueueFunctionInput ReferenceDUTBitwiseFunction DUTBitwiseSourceKinds EXIssueOperandSelection DUTBitwiseImmediateI DUTQueuePayloadOriginIssue DUTSpecialSourceOperands DUTZeroIndexForwarding.
From NutProof Require DUTDecoderLSUNonAtomic DUTQueueFUFunctionOriginIssue DUTQueueFUDecoderRoute ReferenceBitwiseImmediateI ReferenceRFBitwiseData.
Module RecordedIssuePCImmediatePacket.
Theorem recorded_packet_payload_function_fu choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue_store :
 stores owner=Some issue_store ->
 exists enqueue source_store,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(8141%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc(3387%num)source_store) /\
 Store.acc(8088%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3333%num)source_store) /\
 Store.acc(8336%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc(3346%num)source_store) /\
 Store.acc(8337%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(3347%num)source_store) /\
 forall field,field<5 -> Store.acc(DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field)issue_store=
 DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue false source_store).
Proof.
 intro At.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have [older [inputs [past [prior [view [Past [Same Capture]]]]]]]:=Witness owner issue_store At.
 have [Packets [slot [Bound [Index Fields]]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state choices owner past prior Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Issue:is_zero(Store.acc(8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite -Same.
 have [enqueue [second [source_store [Source [Earlier Event]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices owner older inputs past prior view Past Issue.
 have Tail:to_nat(Store.acc(312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot.
 { rewrite Index. exact(@to_nat_from_nat_bounded 2 slot Bound). }
 rewrite Tail in Source.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first _ _ _ _ Event. subst second.
 have Payload:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.history_issue_payload choices owner older inputs past prior view 1 Past (erefl true).
 have PayloadPC:=DUTQueuePayloadOriginIssue.DUTQueuePayloadOriginIssue.history_issue_payload choices owner older inputs past prior view 0 Past (erefl true).
 rewrite Tail Source in Payload PayloadPC.
 have Functions:=DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.same_packet_history_functions choices owner past prior Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have InputFunction:Store.acc(8336%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc(3346%num)source_store).
 { rewrite Same (DUTQueueFunctionInput.DUTQueueFunctionInput.selected_function_input view slot Bound Index)(Functions slot Bound)Source.
   unfold DUTQueueFunctionOrigin.DUTQueueFunctionOrigin.field_value.
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 7 _). }
 have FUs:=DUTQueueFUOrigin.DUTQueueFUOrigin.same_packet_history_functions choices owner past prior Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have InputFU:Store.acc(8337%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(3347%num)source_store).
 { rewrite Same (DUTQueueFUInput.DUTQueueFUInput.selected_function_input view slot Bound Index)(FUs slot Bound)Source.
   unfold DUTQueueFUOrigin.DUTQueueFUOrigin.field_value.
   exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 3 _). }
 exists enqueue,source_store. split;first exact Earlier. split;first exact Event.
 split.
 { rewrite Same. exact PayloadPC. }
 split.
 { rewrite Same. exact Payload. }
 split;first exact InputFunction. split;first exact InputFU.
 intros field Field. rewrite Same (Fields field (DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member field Field))(Packets slot field Bound Field)Source.
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.

End RecordedIssuePCImmediatePacket.
