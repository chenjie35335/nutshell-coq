From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceDUTBitwiseFunction DUTBitwiseSourceKinds EXIssueOperandSelection.
Module CheckerBitwiseOperandSources.
Theorem recorded_packet choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue_store :
 stores owner=Some issue_store ->
 exists enqueue source_store,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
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
 exists enqueue,source_store. split;first exact Earlier. split;first exact Event.
 intros field Field. rewrite Same (Fields field (DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member field Field))(Packets slot field Bound Field)Source.
 unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Theorem same_owner_operand_sources choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner f :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 ReferenceRFStandardSourceGuards.ReferenceRFStandardSourceGuards.ordinary f=true ->
 is_zero(Store.acc(ReferenceRFBitwiseInstruction.ReferenceRFBitwiseInstruction.guard f)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store ex1 wb1 ex2 wb2,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue_store ex1 wb1 ex2 wb2 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store false ex1 wb1 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store true ex2 wb2 /\
 (is_zero(Store.acc(50659%num)source_store)=true ->
 Store.acc(8103%num)issue_store=[::false] /\
 Store.acc(8102%num)issue_store=[::DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f] /\
 Store.acc(8326%num)issue_store=DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded ex1 wb1 issue_store false /\
 (DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f=false ->
 Store.acc(8325%num)issue_store=DUTRFForwardedOperands.DUTRFForwardedOperands.forwarded ex2 wb2 issue_store true)).
Proof.
 intros Slot Ordinary Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [source_store [Earlier [Capture Fields]]]]:=recorded_packet choices k states tokens stores History owner issue_store At.
 have Word:=Fields 0(erefl true). have Kind1:=Fields 3(erefl true). have Kind2:=Fields 4(erefl true).
 change(Store.acc(8378%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3388%num)source_store))in Word.
 change(Store.acc(8103%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(3349%num)source_store))in Kind1.
 change(Store.acc(8102%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(3348%num)source_store))in Kind2.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite (Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store)in Instruction.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 have Pattern:=ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.reference_pattern view f Ordinary Active.
 rewrite Instruction (ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 have [ex1 [wb1 [ex2 [wb2 [Bits [Selected1 [Selected2 [Left Right]]]]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores History owner issue_store At.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view),ex1,wb1,ex2,wb2.
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Instruction.
 split;first exact Bits. split;first exact Selected1. split;first exact Selected2.
 intro Normal.
 have [_ [_ [Raw1 Raw2]]]:=DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.normal_source_kinds source_view f Ordinary Pattern Normal.
 rewrite Raw1 in Kind1. rewrite Raw2 in Kind2.
 change(Store.acc(8103%num)issue_store=[::false])in Kind1.
 have K2:Store.acc(8102%num)issue_store=[::DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f].
 { rewrite Kind2. destruct(DUTBitwiseSourceKinds.DUTBitwiseSourceKinds.immediate f);reflexivity. }
 split;first exact Kind1. split;first exact K2. split;first exact(Left Kind1).
 intro Register. apply Right. rewrite K2 Register. reflexivity.
Qed.
Print Assumptions recorded_packet.
Print Assumptions same_owner_operand_sources.
End CheckerBitwiseOperandSources.
