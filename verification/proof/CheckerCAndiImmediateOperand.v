From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CheckerBitwiseImmediateSource DUTCAndiImmediate DUTCAndiControl.
Module CheckerCAndiImmediateOperand.
Theorem actual_immediate_kind {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 DUTRVCBitwiseFunctionSelection.DUTRVCBitwiseFunctionSelection.pattern(DUTCAndiControl.DUTCAndiControl.selected tt)(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 intro Pattern.
 have Class:=DUTCAndiControl.DUTCAndiControl.actual_class view tt(erefl true)Pattern.
 have Tag:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_class_tag view false.
 change(to_nat(Store.acc 49965%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))in Tag.
 rewrite Class in Tag.
 have Kind:SourceKindTableSemantics.SourceKindTableSemantics.immediate_source(DUTDecodedInstructionSources.DUTDecodedInstructionSources.class_tag false(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
 { rewrite -Tag. destruct(is_zero(Store.acc 50659%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));reflexivity. }
 have [_ Raw]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds view false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in Raw. rewrite Kind in Raw.
 exact(conj Kind Raw).
Qed.
Theorem same_owner_immediate_operand choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner :
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 andB(low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.mask32(DUTCAndiControl.DUTCAndiControl.selected tt))=
 DUTRVCBitwiseFunctionBindings.DUTRVCBitwiseFunctionBindings.literal32(DUTCAndiControl.DUTCAndiControl.selected tt) ->
 exists issue_store enqueue source_store,
 stores owner=Some issue_store /\ enqueue<owner /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store /\
 Store.acc(8098%num)issue_store=zeros 5 /\
 Store.acc(8102%num)issue_store=[::true] /\
 Store.acc(46006%num)issue_store=[::false] /\
 Store.acc(46130%num)issue_store=[::false] /\
 Store.acc(8325%num)issue_store=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Slot Pattern.
 have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
 have [enqueue [source_store [Earlier [Capture [Payload Fields]]]]]:=CheckerBitwiseImmediateSource.CheckerBitwiseImmediateSource.recorded_packet_payload choices k states tokens stores History owner issue_store At.
 have Word:=Fields 0(erefl true). have Index:=Fields 2(erefl true). have Kind:=Fields 4(erefl true).
 change(Store.acc(8378%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(3388%num)source_store))in Word.
 change(Store.acc(8098%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc(3344%num)source_store))in Index.
 change(Store.acc(8102%num)issue_store=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc(3348%num)source_store))in Kind.
 have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have [_ [_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite (Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc(9773%num)(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source_store)in Instruction.
 have Saved:=Capture.
 destruct Capture as [o [i [s [origins [source_view [Prefix [Same Captured]]]]]]]. subst source_store.
 rewrite Instruction (ReferenceDUTBitwiseFunction.ReferenceDUTBitwiseFunction.source_word_low source_view)in Pattern.
 exists issue_store,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view).
 split;first exact At. split;first exact Earlier. split;first exact Saved. split;first exact Instruction.
 have [ImmediateKind RawKind]:=actual_immediate_kind source_view Pattern.
 rewrite RawKind in Kind.
 change(Store.acc(8102%num)issue_store=[::true])in Kind.
 have [_ RawIndex]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract source_view false.
 have [_ Selected]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection source_view false.
 rewrite Selected /DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected2 ImmediateKind in RawIndex.
 change(Store.acc(3344%num)(ActualRegisterLane.ActualRegisterLane.lane_store source_view)=zeros 5)in RawIndex.
 rewrite RawIndex in Index. change(Store.acc(8098%num)issue_store=zeros 5)in Index.
 have Imm:=DUTCAndiImmediate.DUTCAndiImmediate.actual_immediate source_view Pattern.
 rewrite Imm in Payload.
 have [issue_origins [_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have [older [issue_inputs [past [prior [issue_view [Past [SameIssue CaptureIssue]]]]]]]:=Witness owner issue_store At.
 have Zero:=Index. rewrite SameIssue in Zero.
 have EX:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46006 issue_view Zero.
 have WB:=DUTZeroIndexForwarding.DUTZeroIndexForwarding.zero_disables_46130 issue_view Zero.
 have KindView:=Kind. rewrite SameIssue in KindView.
 have Right:=DUTSpecialSourceOperands.DUTSpecialSourceOperands.right_special_operand issue_view KindView EX WB.
 change(Store.acc(46006%num)(ActualRegisterLane.ActualRegisterLane.lane_store issue_view)=[::false])in EX.
 change(Store.acc(46130%num)(ActualRegisterLane.ActualRegisterLane.lane_store issue_view)=[::false])in WB.
 rewrite -SameIssue in EX,WB,Right.
 split;first exact Index. split;first exact Kind. split;first exact EX. split;first exact WB.
 rewrite Right Payload Instruction ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)).
 have Size:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view)))=64 by rewrite /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li_payload size_sext size_cat !size_extract.
 have Keep:=low_size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_li(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store source_view))).
 rewrite Size in Keep. exact Keep.
Qed.
Print Assumptions actual_immediate_kind.
Print Assumptions same_owner_immediate_operand.
End CheckerCAndiImmediateOperand.
