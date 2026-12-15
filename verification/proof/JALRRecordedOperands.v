From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RecordedIssueImmediateFunction JALRSelectedSourceFields JALRRecordedWritebackFields ReferenceJALRSourceIndex ReferenceJALRImmediate ReferenceJALRInstructionFields ReferenceJALRThreeViewFields JALRPatternBits JALRCaptureFunctionFields JALRInstructionClasses DUTDecodedInstructionSources DUTRawRegisterSource DUTRawSourceKinds DUTIssueSelectedOperands.
Module JALRRecordedOperands.









Theorem actual_recorded_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue:
 stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc 32893%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 Store.acc 8103%num issue=[::false] /\
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8099%num issue /\
 forall ex wb,LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex wb issue)=Store.acc 23896%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>At Slot Active IssueUnit.
 have[enqueue[source[Earlier[Capture[Payload[InputFunction[InputFU Fields]]]]]]]:=RecordedIssueImmediateFunction.RecordedIssueImmediateFunction.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Index:=Fields 1 Logic.eq_refl.
 have Kind:=Fields 3 Logic.eq_refl. have RightKind:=Fields 4 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8099%num issue=LoCircuit.LoCircuit.fit(Fuint 5)(Store.acc 3345%num source))in Index.
 change(Store.acc 8103%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind.
 change(Store.acc 8102%num issue=LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in RightKind.
 have[words[Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
 have[_[_ Instructions]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Instruction:=Instructions owner Slot. rewrite(Projection owner)At in Instruction.
 cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Instruction.
 rewrite Word CheckerIssueDecodedOperands.CheckerIssueDecodedOperands.checker_fit in Instruction.
 change(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false source)in Instruction.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Captured]]]]]]]. subst source.
 have[Valid[Accept Decode]]:=ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.active_instruction view Active.
 have Match:=ReferenceLUIGuardExclusion.ReferenceLUIGuardExclusion.selected_pattern ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893 view ReferenceJALRInstructionFields.ReferenceJALRInstructionFields.selected_member Active.
 change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(low 32 JALRInstructionClasses.JALRInstructionClasses.mask)=ReferenceLUIGuardExclusion.ReferenceLUIGuardExclusion.literal32 ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_32893)in Match.
 rewrite Decode Instruction(DUTBitwiseImmediateI.DUTBitwiseImmediateI.source_word_low capture)(low_low _ (leqnn 32))in Match.
 have RawPattern:=JALRRecordedWritebackFields.JALRRecordedWritebackFields.from_low32 _ Match.
 have Pattern:JALRInstructionClasses.JALRInstructionClasses.pattern(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 capture). exact(proj2(JALRPatternBits.JALRPatternBits.pattern_fit _)RawPattern). }
 have Unit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 3 0.
 { move:IssueUnit. by rewrite InputFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have[Clear _]:=JALRCaptureFunctionFields.JALRCaptureFunctionFields.fitted_input_fu_zero_branch_bit capture Pattern Unit.
 have Class:=JALRInstructionClasses.JALRInstructionClasses.actual_class capture false Pattern Clear.
 have[LeftKind RightKindValue]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture false.
 have KindLeft:DUTRawSourceKinds.DUTRawSourceKinds.kind1 false(ActualRegisterLane.ActualRegisterLane.lane_store capture)=false.
 { rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind1 Class /SourceKindTableSemantics.SourceKindTableSemantics.pc_source. by rewrite andbF. }
 have KindRight:DUTRawSourceKinds.DUTRawSourceKinds.kind2 false(ActualRegisterLane.ActualRegisterLane.lane_store capture)=true by rewrite /DUTRawSourceKinds.DUTRawSourceKinds.kind2 Class.
 rewrite KindLeft in LeftKind. rewrite KindRight in RightKindValue.
 change(Store.acc 3349%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)=[::false])in LeftKind.
 change(Store.acc 3348%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)=[::true])in RightKindValue.
 rewrite LeftKind in Kind. change(Store.acc 8103%num issue=[::false])in Kind.
 rewrite RightKindValue in RightKind. change(Store.acc 8102%num issue=[::true])in RightKind.
 have[RawIndex _]:=DUTRawRegisterSource.DUTRawRegisterSource.actual_read_contract capture false.
 have[DecodedIndex _]:=DUTDecodedInstructionSources.DUTDecodedInstructionSources.actual_selection capture false.
 rewrite DecodedIndex in RawIndex.
 have[SelectedIndex _]:=JALRSelectedSourceFields.JALRSelectedSourceFields.actual_source_fields capture Pattern Unit.
 change(Store.acc 3345%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)=DUTDecodedInstructionSources.DUTDecodedInstructionSources.selected1 false(ActualRegisterLane.ActualRegisterLane.lane_store capture))in RawIndex.
 rewrite RawIndex SelectedIndex ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 19 15 _))in Index.
 have RefIndex:=ReferenceJALRSourceIndex.ReferenceJALRSourceIndex.actual_index view Active.
 rewrite Decode Instruction(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 19 15 32 _ Logic.eq_refl)in RefIndex.
 split;first exact Kind. split;first by rewrite RefIndex Index.
 move=>ex wb.
 have Immediate:=JALRSelectedSourceFields.JALRSelectedSourceFields.actual_immediate capture Pattern Unit.
 rewrite Immediate in Payload.
 rewrite(ReferenceJALRImmediate.ReferenceJALRImmediate.actual_immediate view Active)Instruction
 /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand RightKind.
 change(LoCircuit.LoCircuit.fit(Fuint 64)(low 64(Store.acc 8088%num issue))=sext 52(extract 31 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)))).
 rewrite Payload !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 have Width:size(sext 52(extract 31 20(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture))))= 64 by rewrite size_sext size_extract.
 rewrite -{1}Width. exact(low_size _).
Qed.
Print Assumptions actual_recorded_operands.
End JALRRecordedOperands.
