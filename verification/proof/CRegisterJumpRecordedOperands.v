From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CRegisterControlSourceFields CControlReferencePatterns RVCGuardLow32 IMCCControlCapture ReferenceCRegisterJumpSourceIndex RecordedIssueImmediateFunction JALRSelectedSourceFields JALRRecordedWritebackFields ReferenceJALRSourceIndex ReferenceJALRImmediate ReferenceJALRInstructionFields ReferenceJALRThreeViewFields JALRPatternBits JALRCaptureFunctionFields JALRInstructionClasses DUTDecodedInstructionSources DUTRawRegisterSource DUTRawSourceKinds DUTIssueSelectedOperands.
Module CRegisterJumpRecordedOperands.











Theorem actual_recorded_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 {phase previous inputs}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)owner issue op:
 CRegisterControlSourceFields.CRegisterControlSourceFields.register_op op ->stores owner=Some issue ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 is_zero(Store.acc (IMCCControlCapture.IMCCControlCapture.guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 Store.acc 8103%num issue=[::false] /\
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 8099%num issue /\
 forall ex wb,LoCircuit.LoCircuit.fit(Fuint 64)(DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex wb issue)=zeros 64.
Proof.
 move=>Cases At Slot Active IssueUnit.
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
 have[Valid Decode]:=CControlReferencePatterns.CControlReferencePatterns.active_instruction view op Active.
 have Pattern:=CControlReferencePatterns.CControlReferencePatterns.decoded_pattern view op Active.
 rewrite Decode Instruction in Pattern.
 rewrite /IMCCControlCapture.IMCCControlCapture.pattern /CControlCaptureDecode.CControlCaptureDecode.O.pattern /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction MscratchInstructionFields.MscratchInstructionFields.checker_expression_low RVCGuardLow32.RVCGuardLow32.guard_low32 in Pattern.
 change(is_true(IMCCControlCapture.IMCCControlCapture.pattern op(LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)))))in Pattern.
 apply(proj1(IMCCControlCapture.IMCCControlCapture.pattern_fit op _))in Pattern.
 have Unit:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store capture))=from_nat 3 0.
 { move:IssueUnit. by rewrite InputFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. }
 have[Clear _]:=CControlCaptureModes.CControlCaptureModes.register_modes capture op Cases Pattern Unit.
 have[LeftKind RightKindValue]:=CRegisterControlSourceFields.CRegisterControlSourceFields.kinds capture op Cases Pattern Clear.
 rewrite LeftKind in Kind. change(Store.acc 8103%num issue=[::false])in Kind.
 rewrite RightKindValue in RightKind. change(Store.acc 8102%num issue=[::true])in RightKind.
 have RawIndex:=CRegisterControlSourceFields.CRegisterControlSourceFields.index capture op Cases Pattern Clear.
 rewrite RawIndex (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 5 _(size_extract 11 7 _)) in Index.
 have RefIndex:Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 11 7(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { destruct Cases as[Case|Case];subst op;
 first[exact(ReferenceCRegisterJumpSourceIndex.ReferenceCRegisterJumpSourceIndex.actual_index view ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJR Active)|exact(ReferenceCRegisterJumpSourceIndex.ReferenceCRegisterJumpSourceIndex.actual_index view ReferenceCRegisterJumpTarget.ReferenceCRegisterJumpTarget.CJALR Active)]. }
 rewrite Decode Instruction in RefIndex.
 split;first exact Kind. split;first by rewrite RefIndex Index.
 move=>ex wb.
 have Immediate:=CRegisterControlSourceFields.CRegisterControlSourceFields.immediate capture op Cases Pattern. rewrite Immediate in Payload.
 rewrite /DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand RightKind Payload !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)).
 reflexivity.

Qed.
Print Assumptions actual_recorded_operands.
End CRegisterJumpRecordedOperands.
