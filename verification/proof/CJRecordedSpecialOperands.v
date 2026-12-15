From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTIssueSelectedOperands IMCCControlCapture CControlCaptureModes CControlSourceKinds CControlImmediateSelection RecordedIssuePCImmediatePacket IssuePacketPCSpecialValue.
Module CJRecordedSpecialOperands.





Module D. Definition pattern:=NutProof.CControlCaptureDecode.CControlCaptureDecode.O.pattern NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJ. End D.



Theorem selected_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue ex1 wb1 ex2 wb2:
 stores owner=Some issue ->D.pattern(Store.acc 8378%num issue) ->
 firrtl.LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 exists enqueue source,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 D.pattern(Store.acc 3388%num source) /\is_zero(Store.acc 50659%num source)=true /\
 Store.acc 8141%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 39)(Store.acc 3387%num source) /\
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand false ex1 wb1 issue)=CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 8141%num issue) /\
 firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(NutProof.DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand true ex2 wb2 issue)=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j(Store.acc 8378%num issue).
Proof.
 move=>At Pattern InputFU.
 have[enqueue[source[Earlier[Capture[PacketPC[Payload[InputFunction[PacketFU Fields]]]]]]]]:=RecordedIssuePCImmediatePacket.RecordedIssuePCImmediatePacket.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Kind2:=Fields 4 Logic.eq_refl. have Kind1:=Fields 3 Logic.eq_refl.
 change(Store.acc 8378%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8102%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3348%num source))in Kind2.
 change(Store.acc 8103%num issue=firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 3349%num source))in Kind1.
 rewrite Word in Pattern. apply(proj1(IMCCControlCapture.IMCCControlCapture.pattern_fit NutProof.CControlCaptureDecode.CControlCaptureDecode.O.CJ _))in Pattern.
 rewrite PacketFU NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in InputFU.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have[Clear _]:=CControlCaptureModes.CControlCaptureModes.direct_modes capture Pattern InputFU.
 have[RawKind1 RawKind2]:=CControlSourceKinds.CControlSourceKinds.jump_kinds capture Pattern Clear.
 rewrite RawKind1 in Kind1. change(Store.acc 8103%num issue=[::true])in Kind1.
 rewrite RawKind2 in Kind2. change(Store.acc 8102%num issue=[::true])in Kind2.
 have Guard:CControlImmediateSelection.CControlImmediateSelection.pattern CControlImmediateSelection.CControlImmediateSelection.CJ(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { exact(RVCFamilyGuards.RVCFamilyGuards.guard_implies_class _ _ Pattern). }
 have DecodedImm:=CControlImmediateSelection.CControlImmediateSelection.actual_jump_immediate capture Guard.
 have SameImm:NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j(Store.acc 8378%num issue)=NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { rewrite Word /NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j /NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j_payload /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction.
   rewrite !DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64;try reflexivity.
   rewrite !MscratchInstructionFields.MscratchInstructionFields.same_token_field;try reflexivity.
   rewrite !DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64;reflexivity. }
 have Size:size(NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j(NutProof.DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture)))=64.
 { rewrite -NutProof.DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_j_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50059 _). }
 have PCValue:=IssuePacketPCSpecialValue.IssuePacketPCSpecialValue.recorded choices k states tokens stores History owner issue At.
 exists enqueue,(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store capture).
 split;first exact Earlier. split;first exact Saved. split;first exact Pattern. split;first exact Clear. split;first exact PacketPC.
 split.
 - rewrite /NutProof.DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind1 PCValue /CommitPCContract.CommitPCContract.pc_sign_extension39 !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). reflexivity.
 - rewrite /NutProof.DUTIssueSelectedOperands.DUTIssueSelectedOperands.selected_operand Kind2 Payload DecodedImm SameImm !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low !(low_low _ (leqnn 64)). by rewrite -Size low_size.
Qed.
Print Assumptions selected_operands.
End CJRecordedSpecialOperands.
