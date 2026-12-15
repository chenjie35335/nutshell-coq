From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTIssueSelectedOperands AUIPCSelectedSourceFields AUIPCCaptureFunctionFields RecordedIssuePCImmediatePacket IssuePacketPCSpecialValue CSRRegisterSourceKindRoute.
From NutProof Require IMCCControlCapture DUTCBranchCaptureFunction CControlImmediateSelection DUTBranchImmediateLookup DUTBranchSelectedOperands BranchInstruction DUTQueuePayloadCaptureInput.
Module CBRecordedImmediate.









Theorem recorded choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue op:
 DUTCBranchCaptureFunction.DUTCBranchCaptureFunction.branch_op op ->stores owner=Some issue ->CControlCaptureDecode.CControlCaptureDecode.O.pattern op(Store.acc 8378%num issue) ->
 LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 Store.acc 8088%num issue=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(Store.acc 8378%num issue).
Proof.
 move=>Cases At Pattern InputFU.
 have[enqueue[source[Earlier[Capture[PacketPC[Payload[InputFunction[PacketFU Fields]]]]]]]]:=RecordedIssuePCImmediatePacket.RecordedIssuePCImmediatePacket.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl.
 change(Store.acc 8378%num issue=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 rewrite Word in Pattern. apply(proj1(IMCCControlCapture.IMCCControlCapture.pattern_fit op _))in Pattern.
 rewrite PacketFU ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in InputFU.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have Guard:CControlImmediateSelection.CControlImmediateSelection.pattern (match op with CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ=>CControlImmediateSelection.CControlImmediateSelection.CBNEZ|_=>CControlImmediateSelection.CControlImmediateSelection.CBEQZ end)(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { have Class:=RVCFamilyGuards.RVCFamilyGuards.guard_implies_class _ _ Pattern.
 destruct Cases as[Case|Case];subst op;exact Class. }
 have Allowed:(match op with CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ=>CControlImmediateSelection.CControlImmediateSelection.CBNEZ|_=>CControlImmediateSelection.CControlImmediateSelection.CBEQZ end)=CControlImmediateSelection.CControlImmediateSelection.CBEQZ \/(match op with CControlCaptureDecode.CControlCaptureDecode.O.CBNEZ=>CControlImmediateSelection.CControlImmediateSelection.CBNEZ|_=>CControlImmediateSelection.CControlImmediateSelection.CBEQZ end)=CControlImmediateSelection.CControlImmediateSelection.CBNEZ.
 { destruct Cases as[Case|Case];subst op;[left|right];reflexivity. }
 have Decoded:=CControlImmediateSelection.CControlImmediateSelection.actual_branch_immediate capture _ Allowed Guard.
 have SameImm:DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(Store.acc 8378%num issue)=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)).
 { rewrite Word /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b /DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b_payload /DUTRawRegisterSource.DUTRawRegisterSource.instruction_word /DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite !DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64;try reflexivity.
 rewrite !MscratchInstructionFields.MscratchInstructionFields.same_token_field;try reflexivity.
 rewrite !DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64;reflexivity. }
 have Width:size(DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b(DUTRawRegisterSource.DUTRawRegisterSource.instruction_word false(ActualRegisterLane.ActualRegisterLane.lane_store capture)))= 64.
 { rewrite -DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.rvc_b_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50057 _). }
 rewrite SameImm Payload Decoded.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ Width).
Qed.
Print Assumptions recorded.
End CBRecordedImmediate.
