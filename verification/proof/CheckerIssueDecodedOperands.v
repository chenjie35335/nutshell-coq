From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require CheckerIssueStoreOrigin EXFunctionIssueWitness EXFunctionJointHistory DUTQueueFunctionOriginIssue DUTQueueIssueOrigin DUTQueueOriginInstructionIndices DUTDecodedInstructionSources.
Module CheckerIssueDecodedOperands.
Local Opaque lo_module_0_stmts.
Theorem recorded_decoded_capture choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue_store :
 stores owner=Some issue_store ->
 exists enqueue second source_store,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source_store /\
 Store.acc (8378%num) issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTRawRegisterSource.DUTRawRegisterSource.instruction second)source_store) /\
 Store.acc (8099%num) issue_store=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second source_store /\
 Store.acc (8098%num) issue_store=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second source_store.
Proof.
 intro At.
 have [origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have [older [inputs [past [prior [view [Past [Same Capture]]]]]]]:=Witness owner issue_store At.
 have [Packets [slot [Bound [Index Fields]]]]:=DUTQueueFunctionOriginIssue.DUTQueueFunctionOriginIssue.history_packet_state choices owner past prior Past _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Issue:is_zero(Store.acc (8324%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite -Same.
 have [enqueue [second [source_store [Source [Earlier Event]]]]]:=DUTQueueIssueOrigin.DUTQueueIssueOrigin.issue_has_input_capture choices owner older inputs past prior view Past Issue.
 have Tail:to_nat(Store.acc (312%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=slot.
 { rewrite Index. exact (@to_nat_from_nat_bounded 2 slot Bound). }
 rewrite Tail in Source.
 have Input:forall field,field<5 -> Store.acc(DUTQueuePacketIssue.DUTQueuePacketIssue.actual_input field)issue_store=DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value field(DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.InputPacket enqueue second source_store).
 { intros field Field. rewrite Same (Fields field (DUTQueuePacketOriginIssue.DUTQueuePacketOriginIssue.field_member field Field)) (Packets slot field Bound Field) Source.
   unfold DUTQueuePacketOriginHistory.DUTQueuePacketOriginHistory.field_value.
   exact (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _). }
 have [Left Right]:=DUTQueueOriginInstructionIndices.DUTQueueOriginInstructionIndices.history_read_indices choices owner past prior Past slot Bound.
 rewrite Source in Left,Right.
 have Word:=Input 0 (erefl true). have Index1:=Input 1 (erefl true). have Index2:=Input 2 (erefl true).
 rewrite Left in Index1. rewrite Right in Index2.
 have Saved:=Event.
 destruct Event as [o [i [s [prior_source [capture_view [Prefix [SourceStore [position [Position Captured]]]]]]]]].
 subst source_store.
 have [Transport1 Transport2]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selection_transport capture_view second.
 change(Store.acc (8099%num) issue_store=DUTInstructionReadIndices.DUTInstructionReadIndices.selected1 second (ActualRegisterLane.ActualRegisterLane.lane_store capture_view)) in Index1.
 change(Store.acc (8098%num) issue_store=DUTInstructionReadIndices.DUTInstructionReadIndices.selected2 second (ActualRegisterLane.ActualRegisterLane.lane_store capture_view)) in Index2.
 rewrite Transport1 in Index1. rewrite Transport2 in Index2.
 exists enqueue,second,(ActualRegisterLane.ActualRegisterLane.lane_store capture_view).
 split; first exact Earlier. split; first exact Saved. split; first exact Word.
 exact (conj Index1 Index2).
Qed.
Definition compressed word := ~~(extract 1 0 word == [::true;true]).
Definition index1 second source word := LoCircuit.LoCircuit.fit(Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.pc_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second source) then zeros 5 else
 if compressed word then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag second false source)word else extract 19 15 word).
Definition index2 second source word := LoCircuit.LoCircuit.fit(Fuint 5)
 (if SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag second source) then zeros 5 else
 if compressed word then DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.decoded(DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag second true source)word else extract 24 20 word).
Lemma checker_fit word : EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word(LoCircuit.LoCircuit.fit(Fuint 64)word)=MscratchInstructionFields.MscratchInstructionFields.checker_expression word.
Proof.
 change(MscratchInstructionFields.MscratchInstructionFields.checker_expression(LoCircuit.LoCircuit.fit(Fuint 64)word)=MscratchInstructionFields.MscratchInstructionFields.checker_expression word).
 rewrite !MscratchInstructionFields.MscratchInstructionFields.checker_expression_low.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent 64 word). reflexivity.
Qed.
Theorem checker_same_owner_indices choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 forall state,LoCircuit.LoCircuit.state_at [::] states=Some state ->
 forall owner,EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue_store enqueue second source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source_store /\
 Store.acc (9773%num)(LoCircuit.LoCircuit.current_values state)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word second source_store /\
 Store.acc (8099%num)issue_store=index1 second source_store(Store.acc (9773%num)(LoCircuit.LoCircuit.current_values state)) /\
 Store.acc (8098%num)issue_store=index2 second source_store(Store.acc (9773%num)(LoCircuit.LoCircuit.current_values state)).
Proof.
 intros History state Root owner Slot.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [second [source_store [Earlier [Capture [Word [Left Right]]]]]]]:=recorded_decoded_capture choices k states tokens stores History owner issue_store At.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words state Root.
 have Instruction:=Instructions owner Slot. rewrite (Projection owner) At in Instruction.
 cbn [EXFunctionHistory.EXFunctionHistory.field_value] in Instruction.
 rewrite Word checker_fit in Instruction.
 exists issue_store,enqueue,second,source_store.
 split; first exact At. split; first exact Earlier. split; first exact Capture. split; first exact Instruction.
 rewrite Instruction Left Right. split; reflexivity.
Qed.
Print Assumptions recorded_decoded_capture.
Print Assumptions checker_same_owner_indices.
End CheckerIssueDecodedOperands.
