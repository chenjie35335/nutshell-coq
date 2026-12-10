From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTIssueSelectedOperands AUIPCSelectedSourceFields AUIPCCaptureFunctionFields RecordedIssuePCImmediatePacket IssuePacketPCSpecialValue CSRRegisterSourceKindRoute.
From NutProof Require DUTBranchImmediateLookup DUTBranchSelectedOperands BranchInstruction DUTQueuePayloadCaptureInput.
Module BranchRecordedImmediate.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module U:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Module B:=BranchInstruction.BranchInstruction.
Theorem recorded choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue n:
 n<6 ->stores owner=Some issue ->B.branch_pattern n(Store.acc 8378%num issue) ->
 C.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 Store.acc 8088%num issue=U.normal_b(Store.acc 8378%num issue).
Proof.
 move=>Bound At Pattern InputFU.
 have[enqueue[source[Earlier[Capture[PacketPC[Payload[InputFunction[PacketFU Fields]]]]]]]]:=RecordedIssuePCImmediatePacket.RecordedIssuePCImmediatePacket.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl.
 change(Store.acc 8378%num issue=C.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 rewrite Word in Pattern. apply(proj1(DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_fit n _))in Pattern.
 rewrite PacketFU P.fit_idempotent in InputFU.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have RawPattern:B.branch_pattern n(Store.acc 48390%num(A.lane_store capture)).
 { move:Pattern. rewrite(DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 capture).
   exact(proj1(DUTBranchSelectedOperands.DUTBranchSelectedOperands.pattern_fit n _)). }
 have Decoded:=DUTBranchImmediateLookup.DUTBranchImmediateLookup.actual_immediate capture n Bound RawPattern InputFU.
 have SameImm:U.normal_b(Store.acc 8378%num issue)=U.normal_b(R.instruction_word false(A.lane_store capture)).
 { rewrite Word /U.normal_b /U.normal_b_payload /R.instruction_word /R.instruction.
   rewrite !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 8 Logic.eq_refl)
   !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 30 25 Logic.eq_refl)
   !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 7 7 Logic.eq_refl)
   !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 31 31 Logic.eq_refl).
   rewrite !(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 11 8 Logic.eq_refl)
   !(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 30 25 Logic.eq_refl)
   !(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 7 7 Logic.eq_refl)
   !(MscratchInstructionFields.MscratchInstructionFields.same_token_field _ 31 31 Logic.eq_refl).
   rewrite !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 11 8 Logic.eq_refl)
   !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 30 25 Logic.eq_refl)
   !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 7 7 Logic.eq_refl)
   !(DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 31 31 Logic.eq_refl).
   reflexivity. }
 have Width:size(U.normal_b(R.instruction_word false(A.lane_store capture)))= 64.
 { rewrite -U.normal_b_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50205 _). }
 rewrite SameImm Payload Decoded.
 exact(P.fit_at_width 64 _ Width).
Qed.
Theorem capture_input choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue:
 stores owner=Some issue ->Store.acc 8323%num issue=C.fit(Fuint 64)(Store.acc 8088%num issue).
Proof.
 move=>At.
 have[origins[_ Witness]]:=EXFunctionIssueWitness.EXFunctionIssueWitness.history_has_packet_sources choices k states tokens stores History.
 have[older[inputs[past[prior[view[Prefix[Same Capture]]]]]]]:=Witness owner issue At.
 rewrite Same.
 exact(DUTQueuePayloadCaptureInput.DUTQueuePayloadCaptureInput.actual_capture_input view 1 ltac:(cbn[DUTQueuePayloadSelectionBindings.DUTQueuePayloadSelectionBindings.fields iota List.In];tauto)).
Qed.
Print Assumptions recorded.
End BranchRecordedImmediate.
