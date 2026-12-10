From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require EXFunctionIssueWitness DUTQueueFUFunctionOriginIssue DUTQueueIssueOrigin DUTQueueOriginInstructionIndices DUTDecodedInstructionSources DUTRawSourceKinds DUTQueueNoSecondCapture DUTMemoryZeroWriteOperandDecode DUTMemoryZeroWriteOperandActual EXIssuePayloadHistory ReferenceMemoryZeroWriteInstruction.
Module DUTMemoryZeroWriteOperandIssue.
Local Opaque lo_module_0_stmts.
Theorem recorded_byte_source choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue_store :
 stores owner=Some issue_store ->
 Store.acc 8337%num issue_store=from_nat 3 1 ->
 exists enqueue second source_store,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue second source_store /\
 Store.acc (8378%num) issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(DUTRawRegisterSource.DUTRawRegisterSource.instruction second)source_store) /\
 Store.acc (8099%num) issue_store=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 second source_store /\
 Store.acc (8098%num) issue_store=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 second source_store /\
 Store.acc 8102%num issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(DUTRawSourceKinds.DUTRawSourceKinds.input2 second)source_store) /\
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(if second then 2917%num else 3347%num)source_store)=from_nat 3 1.
Proof.
 intros At InputFU.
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
 have [fu_slot [FuBound [FuIndex [FuWord [Function FuValue]]]]]:=DUTQueueFUFunctionOriginIssue.DUTQueueFUFunctionOriginIssue.same_origin_instruction_function_fu choices owner older inputs past prior view Past.
 have SameSlot:fu_slot=slot.
 { have SameIndex:from_nat 2 fu_slot=from_nat 2 slot by rewrite -FuIndex Index.
   have Numeric:=f_equal to_nat SameIndex. rewrite (@to_nat_from_nat_bounded 2 _ FuBound)(@to_nat_from_nat_bounded 2 _ Bound)in Numeric. exact Numeric. }
 subst fu_slot. rewrite Source in FuValue. rewrite -Same in FuValue.
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc(if second then 2917%num else 3347%num)source_store)=from_nat 3 1.
 { rewrite -InputFU FuValue. destruct second;reflexivity. }
 have Kind2:=Input 4(erefl true).
 have Kind:Store.acc 8102%num issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(DUTRawSourceKinds.DUTRawSourceKinds.input2 second)source_store).
 { exact Kind2. }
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
 exact (conj Index1(conj Index2(conj Kind SourceFU))).
Qed.

Theorem recorded_byte_zero choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue:
 stores owner=Some issue ->Store.acc 8337%num issue=from_nat 3 1 ->
 ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(Store.acc 8378%num issue) ->
 extract 24 20(Store.acc 8378%num issue)=zeros 5 ->
 Store.acc 8325%num issue=zeros 64.
Proof.
 move=> At FU Pattern Field.
 have[enqueue[second[source[Earlier[Event[Word[Left[Right[Kind SourceFU]]]]]]]]]:=recorded_byte_source choices k states tokens stores History owner issue At FU.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices enqueue second source Event. subst second.
 destruct Event as[o[i[past[origins[view[Past[Same Captured]]]]]]]. subst source.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have RawPattern:ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word in Pattern.
   change(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Pattern.
   rewrite Raw ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Pattern.
   unfold ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_pattern in Pattern |- *.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have RawKind:=DUTMemoryZeroWriteOperandDecode.DUTMemoryZeroWriteOperandDecode.byte_register_source view RawPattern SourceFU.
 have KindZero:Store.acc 8102%num issue=[::false].
 { change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Kind.
   rewrite Kind RawKind. reflexivity. }
 have[_ ActualKind]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 rewrite RawKind in ActualKind.
 have Imm:DUTRawSourceKinds.DUTRawSourceKinds.kind2 false(ActualRegisterLane.ActualRegisterLane.lane_store view)=false by injection ActualKind.
 have Normal:extract 1 0(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 1 0(erefl true)).
   change(extract 1 0(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=[::true;true]).
   rewrite -Word. change(high 2(low 2(Store.acc 8378%num issue))=[::true;true]).
   rewrite -{1}(size_low 2(Store.acc 8378%num issue)) high_size. exact(ReferenceMemoryZeroWriteInstruction.ReferenceMemoryZeroWriteInstruction.sb_low_two _ Pattern). }
 have SourceField:extract 24 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store view))=zeros 5.
 { unfold DUTRawRegisterSource.DUTRawRegisterSource.instruction_word.
   rewrite(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 24 20(erefl true)).
   change(extract 24 20(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=zeros 5).
   rewrite -Word. exact Field. }
 have IndexWord:Store.acc 8098%num issue=zeros 5.
 { rewrite Right. unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2.
   unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Imm. rewrite Imm. unfold DUTRawRegisterSource.DUTRawRegisterSource.is_compressed. rewrite Normal eqxx SourceField. reflexivity. }
 have[recorded_origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older_issue[issue_inputs[issue_states[issue_origins[issue_view[PastIssue[SameIssue CapturedIssue]]]]]]]:=Witness owner issue At.
 rewrite SameIssue in IndexWord KindZero |- *.
 exact(DUTMemoryZeroWriteOperandActual.DUTMemoryZeroWriteOperandActual.actual_zero issue_view IndexWord KindZero).
Qed.
Print Assumptions recorded_byte_source.
Print Assumptions recorded_byte_zero.
End DUTMemoryZeroWriteOperandIssue.
