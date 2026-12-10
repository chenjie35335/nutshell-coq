From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require DUTIssueSelectedOperands JALPatternBits JALCaptureFunctionFields RecordedIssuePCImmediatePacket IssuePacketPCSpecialValue CSRRegisterSourceKindRoute JALSelectedImmediate.
Module JALRecordedSpecialOperands.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module C:=LoCircuit.LoCircuit.
Module D:=JALInstructionClasses.JALInstructionClasses.
Module S:=DUTIssueSelectedOperands.DUTIssueSelectedOperands.
Module R:=DUTRawRegisterSource.DUTRawRegisterSource.
Module U:=DUTImmediatePayloadFormats.DUTImmediatePayloadFormats.
Theorem selected_operands choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)owner issue ex1 wb1 ex2 wb2:
 stores owner=Some issue ->D.pattern(Store.acc 8378%num issue) ->
 C.fit(Fuint 3)(Store.acc 8337%num issue)=from_nat 3 0 ->
 exists enqueue source,
 enqueue<owner /\ DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source /\
 D.pattern(Store.acc 3388%num source) /\is_zero(Store.acc 50659%num source)=true /\
 Store.acc 8141%num issue=C.fit(Fuint 39)(Store.acc 3387%num source) /\
 C.fit(Fuint 64)(S.selected_operand false ex1 wb1 issue)=CommitPCContract.CommitPCContract.pc_sign_extension39(Store.acc 8141%num issue) /\
 C.fit(Fuint 64)(S.selected_operand true ex2 wb2 issue)=U.normal_j(Store.acc 8378%num issue).
Proof.
 move=>At Pattern InputFU.
 have[enqueue[source[Earlier[Capture[PacketPC[Payload[InputFunction[PacketFU Fields]]]]]]]]:=RecordedIssuePCImmediatePacket.RecordedIssuePCImmediatePacket.recorded_packet_payload_function_fu choices k states tokens stores History owner issue At.
 have Word:=Fields 0 Logic.eq_refl. have Kind2:=Fields 4 Logic.eq_refl. have Kind1:=Fields 3 Logic.eq_refl.
 change(Store.acc 8378%num issue=C.fit(Fuint 64)(Store.acc 3388%num source))in Word.
 change(Store.acc 8102%num issue=C.fit(Fuint 1)(Store.acc 3348%num source))in Kind2.
 change(Store.acc 8103%num issue=C.fit(Fuint 1)(Store.acc 3349%num source))in Kind1.
 rewrite Word in Pattern. apply(proj1(JALPatternBits.JALPatternBits.pattern_fit _))in Pattern.
 rewrite PacketFU P.fit_idempotent in InputFU.
 have Saved:=Capture.
 destruct Capture as[o[i[s[origins[capture[Prefix[Same Event]]]]]]]. subst source.
 have[Clear _]:=JALCaptureFunctionFields.JALCaptureFunctionFields.fitted_input_fu_zero_branch_bit capture Pattern InputFU.
 have Class:=D.actual_class capture false Pattern Clear.
 have NotLUI:DUTRawLUIFlag.DUTRawLUIFlag.is_lui false(L.lane_store capture)=false.
 { change(extract 6 0(MscratchInstructionFields.MscratchInstructionFields.checker_expression(Store.acc 3388%num(L.lane_store capture)))==from_nat 7 55=false).
   have /eqP Match:=Pattern. have Low:=f_equal(low 7)Match.
   rewrite(low_low _ (Logic.eq_refl true:7<=64))(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones 7 _ D.mask Logic.eq_refl)in Low.
   rewrite MscratchInstructionFields.MscratchInstructionFields.same_token_field;last reflexivity.
   rewrite (DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64 _ 6 0 Logic.eq_refl) ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_zero -Low. reflexivity. }
 have[RawKind1 RawKind2]:=DUTRawSourceKinds.DUTRawSourceKinds.actual_kinds capture false.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind1 in RawKind1. rewrite NotLUI Class in RawKind1.
 unfold DUTRawSourceKinds.DUTRawSourceKinds.kind2 in RawKind2. rewrite Class in RawKind2.
 rewrite RawKind1 in Kind1. change(Store.acc 8103%num issue=[::true])in Kind1.
 rewrite RawKind2 in Kind2. change(Store.acc 8102%num issue=[::true])in Kind2.
 have DecodedImm:=JALSelectedImmediate.JALSelectedImmediate.actual_immediate capture Pattern InputFU.
 have SameImm:U.normal_j(Store.acc 8378%num issue)=U.normal_j(R.instruction_word false(L.lane_store capture)).
 { rewrite Word /U.normal_j /U.normal_j_payload /R.instruction_word /R.instruction.
   rewrite !DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64;try reflexivity.
   rewrite !MscratchInstructionFields.MscratchInstructionFields.same_token_field;try reflexivity.
   rewrite !DUTRawRegisterIndexSemantics.DUTRawRegisterIndexSemantics.extract_fit64;reflexivity. }
 have Size:size(U.normal_j(R.instruction_word false(L.lane_store capture)))=64.
 { rewrite -U.normal_j_value. exact(DUTImmediatePayloadExpressions.DUTImmediatePayloadExpressions.size_word_50201 _). }
 have PCValue:=IssuePacketPCSpecialValue.IssuePacketPCSpecialValue.recorded choices k states tokens stores History owner issue At.
 exists enqueue,(L.lane_store capture).
 split;first exact Earlier. split;first exact Saved. split;first exact Pattern. split;first exact Clear. split;first exact PacketPC.
 split.
 - rewrite /S.selected_operand Kind1 PCValue /CommitPCContract.CommitPCContract.pc_sign_extension39 !P.fit_uint_low !(low_low _ (leqnn 64)). reflexivity.
 - rewrite /S.selected_operand Kind2 Payload DecodedImm SameImm !P.fit_uint_low !(low_low _ (leqnn 64)). by rewrite -Size low_size.
Qed.
End JALRecordedSpecialOperands.
