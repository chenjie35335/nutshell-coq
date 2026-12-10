From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel.
From NutProof Require EXFunctionIssueWitness DUTQueueFUFunctionOriginIssue DUTQueueIssueOrigin DUTQueueOriginInstructionIndices DUTDecodedInstructionSources DUTRawSourceKinds DUTQueueNoSecondCapture DUTMemoryZeroStoreOperandDecode DUTMemoryZeroWriteOperandActual EXIssuePayloadHistory MemoryZeroStoreInstruction DUTMemoryZeroWriteOperandIssue.
Module DUTMemoryZeroStoreOperandIssue.
Theorem recorded_store_zero choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores) owner issue:
 stores owner=Some issue ->Store.acc 8337%num issue=from_nat 3 1 ->
 MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.ordinary_store_pattern(Store.acc 8378%num issue) ->
 extract 24 20(Store.acc 8378%num issue)=zeros 5 ->
 Store.acc 8325%num issue=zeros 64.
Proof.
 move=> At FU [size [Bound Pattern]] Field.
 have[enqueue[second[source[Earlier[Event[Word[Left[Right[Kind SourceFU]]]]]]]]]:=DUTMemoryZeroWriteOperandIssue.DUTMemoryZeroWriteOperandIssue.recorded_byte_source choices k states tokens stores History owner issue At FU.
 have First:=DUTQueueNoSecondCapture.DUTQueueNoSecondCapture.capture_is_first choices enqueue second source Event. subst second.
 destruct Event as[o[i[past[origins[view[Past[Same Captured]]]]]]]. subst source.
 have Raw:=DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 view.
 have RawPattern:MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { rewrite Word in Pattern.
   change(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern size(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view))))in Pattern.
   rewrite Raw ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Pattern.
   unfold MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.store_pattern in Pattern |- *.
   rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:32<=64))in Pattern. exact Pattern. }
 have RawKind:=DUTMemoryZeroStoreOperandDecode.DUTMemoryZeroStoreOperandDecode.store_register_source view size Bound RawPattern SourceFU.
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
   rewrite -{1}(size_low 2(Store.acc 8378%num issue)) high_size. exact(MemoryZeroStoreInstruction.MemoryZeroStoreInstruction.normal_low_two size _ Bound Pattern). }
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
Print Assumptions recorded_store_zero.
End DUTMemoryZeroStoreOperandIssue.
