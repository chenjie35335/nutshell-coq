From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CheckerBitwiseRegisterReadAgreement CheckerBitwiseRegisterIndices DUTQueueControlOriginIssue DUTQueueControlCaptureInput DUTBitwiseDestinationPorts CheckerBitwiseOperandSources ReferenceDUTBitwiseFunction DUTBitwiseSourceKinds EXIssueOperandSelection DUTBitwiseImmediateI DUTDecodedInstructionSources.
From NutProof Require CheckerBitwiseReadEnable CheckerRVCBitwiseReadAgreement ReferenceDUTRVCBitwiseFunction DUTRVCBitwiseDestination.
From NutProof Require ReferenceCADDWSourceFields ReferenceCADDWGuardExclusion CADDWRawSourceFields CADDWCaptureDestination CADDWCaptureSourceKinds.
Module CheckerCADDWReadEnable.
Theorem same_owner_enabled_fields choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc(23665%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists issue_store enqueue source_store ex1 wb1 ex2 wb2,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 DUTRFForwardedOperands.DUTRFForwardedOperands.forwarding_bits issue_store ex1 wb1 ex2 wb2 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store false ex1 wb1 /\
 EXIssueOperandSelection.EXIssueOperandSelection.selected_writer issue_store true ex2 wb2 /\
 Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num source_store)] /\
 (is_zero(Store.acc(50659%num)source_store)=true ->
 Store.acc(8103%num)issue_store=[::false] /\
 Store.acc(8102%num)issue_store=[::false] /\
 Store.acc(8099%num)issue_store=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))9 7 /\
 Store.acc(8098%num)issue_store=DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))4 2).
Proof.
 intros Slot Active.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [source_store [Earlier [Capture [Fields WEN]]]]]:=CheckerBitwiseReadEnable.CheckerBitwiseReadEnable.recorded_packet choices k states tokens stores History owner issue_store At.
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
 have Index1:=Fields 1(erefl true). have Index2:=Fields 2(erefl true).
 change(Store.acc 8099%num issue_store=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source_store))in Index1.
 change(Store.acc 8098%num issue_store=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3344%num source_store))in Index2.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 have[Valid Decode]:=ReferenceCADDWSourceFields.ReferenceCADDWSourceFields.active_instruction view Active.
 have Match:=ReferenceCSUBGuardExclusion.ReferenceCSUBGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665 view ReferenceCADDWGuardExclusion.ReferenceCADDWGuardExclusion.selected_member Active.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low source_view)in Match.
 have RawPattern:=ReferenceCADDWSourceFields.ReferenceCADDWSourceFields.pattern_from_low_match _ Match.
 have Pattern:CADDWInstructionClassDecode.CADDWInstructionClassDecode.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view). exact(proj2(CADDWRawSourceFields.CADDWRawSourceFields.pattern_fit _)RawPattern). }
 have [ex1 [wb1 [ex2 [wb2 [Bits [Selected1 [Selected2 [Left Right]]]]]]]]:=EXIssueOperandSelection.EXIssueOperandSelection.recorded_register_operands choices k states tokens stores History owner issue_store At.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view),ex1,wb1,ex2,wb2.
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Instruction.
 split;first exact Bits. split;first exact Selected1. split;first exact Selected2.
 have Enable:=CADDWCaptureDestination.CADDWCaptureDestination.actual_write_port source_view Pattern.
 rewrite Enable in WEN.
 have WENValue:Store.acc 8333%num issue_store=[::is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))].
 { rewrite WEN. destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view)));reflexivity. }
 split;first exact WENValue.
 intro Normal.
 have[Raw1 Raw2]:=CADDWCaptureSourceKinds.CADDWCaptureSourceKinds.normal_source_kinds source_view Pattern Normal.
 rewrite Raw1 in Kind1. rewrite Raw2 in Kind2.
 change(Store.acc(8103%num)issue_store=[::false])in Kind1.
 have K2:Store.acc(8102%num)issue_store=[::false].
 { rewrite Kind2. destruct(false);reflexivity. }
 split;first exact Kind1. split;first exact K2.
 have [RawIndex1 RawIndex2]:=CADDWRawSourceFields.CADDWRawSourceFields.normal_indices source_view Pattern Normal.
 split.
 - rewrite Index1 RawIndex1 -Instruction. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime;by rewrite size_cat size_from_nat.
 - rewrite Index2 RawIndex2 -Instruction. apply ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width; unfold DUTRVCBitwiseReadIndices.DUTRVCBitwiseReadIndices.prime_index,DUTRVCDecodedRegisters.DUTRVCDecodedRegisters.prime;by rewrite size_cat size_from_nat.
Qed.
End CheckerCADDWReadEnable.
